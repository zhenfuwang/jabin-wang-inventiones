import JabinWang.JFA.Commutator

/-!
# From a distributional equation to smooth kinetic approximations

We separate the PDE, spatial Sobolev bounds, and the choice of the
continuous representative. The smoothing procedure applies on the
whole vector space, even when the probability law lives in one cell.
-/

namespace JabinWang.JFA
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V} {m : Measure (Point V)}
  {f : Point V → ℝ} {a : ℝ → Phase V → V} {X G : Point V → V} {σ T B : ℝ}

/-- Distributional data on time and phase space, with zero extension
permitted outside the time interval for all spatial derivatives. -/
structure KineticData (m : Measure (Point V)) (e : OrthonormalBasis (Fin d) ℝ V)
    (a : ℝ → Phase V → V) (f : Point V → ℝ) (X G : Point V → V) (σ T B : ℝ) : Prop where
  positive : 0 < T
  nonneg : 0 ≤ B
  density : LocallyIntegrable f m
  space : LocallyIntegrable X m
  gradient : LocallyIntegrable G m
  transport : LocallyIntegrable (transportTerm a X G) m
  lower : ∀ᵐ u ∂m, 0 ≤ f u
  upper : ∀ u : Point V, u.1 ∈ Icc 0 T → ‖f u‖ ≤ B
  boundX : ∀ᵐ u ∂m, ‖X u‖ ≤ B
  boundG : ∀ᵐ u ∂m, ‖G u‖ ≤ B
  force : ∀ s ∈ Icc 0 T, ∀ z, ‖a s z‖ ≤ B
  dx : ∀ v, WeakPartial m f (fun y => ⟪X y,v⟫) (0,v,0)
  dv : ∀ v, WeakPartial m f (fun y => ⟪G y,v⟫) (0,0,v)
  equation : KineticEquation m e f (transportTerm a X G) G σ T

variable [m.IsAddHaarMeasure]

def regularize (m : Measure (Point V)) (hT : 0 < T) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Point V → F) (j : ℕ) : Point V → F :=
  smoothAt m (radius_pos hT j) g ∘ inward T j

namespace KineticData

variable (h : KineticData m e a f X G σ T B)
include h

theorem profile (j : ℕ) :
    SmoothProfile (regularize m h.positive f j) (regularize m h.positive G j) := by
  have hf := smoothAt_smooth (radius_pos h.positive j) h.density
  have hg := smoothAt_smooth (radius_pos h.positive j) h.gradient
  refine ⟨hf.comp (inward_smooth _ _),hg.comp (inward_smooth _ _),?_,?_⟩
  · intro u
    rw [regularize,Function.comp_apply,smoothAt_eq]
    exact integral_nonneg_of_ae (h.lower.mono fun y hy =>
      mul_nonneg ((bump _ _).nonneg_normed _) hy)
  · intro u v
    rw [regularize,inward_derivative hf]
    simp only [mul_zero]
    exact smoothAt_partial _ h.density h.gradient (h.dv v) _

theorem value_bound (j : ℕ) {u : Point V} (hu : u.1 ∈ Icc 0 T) :
    ‖regularize m h.positive f j u‖ ≤ B :=
  smoothAt_bound _ _ fun y hy => h.upper y (inward_closed h.positive hu j
    (ball_subset_closedBall hy)).1

theorem gradient_bound (j : ℕ) (u : Point V) :
    ‖regularize m h.positive G j u‖ ≤ B :=
  smoothAt_bound_ae _ _ (h.boundG.mono fun _ hy _ => hy)

/-- Exact residual, with the commutator and time correction separated. -/
theorem error (j : ℕ) {u : Point V} (hu : u.1 ∈ Icc 0 T) :
    kineticResidual e a σ (regularize m h.positive f j) (regularize m h.positive G j) u =
      commutator m (radius_pos h.positive j) a X G u (inward T j u) -
      6 / T * (radius T j *
        fderiv ℝ (smoothAt m (radius_pos h.positive j) f) (inward T j u) (1,0,0)) := by
  have hr := radius_pos h.positive j
  have hf := smoothAt_smooth hr h.density
  have hg := smoothAt_smooth hr h.gradient
  rw [kineticResidual,regularize,regularize,inward_streaming hf h.positive,
    inward_divV hg,← h.equation.smooth hr h.density h.gradient _ (inward_ball h.positive hu j),
    smoothAt_partial hr h.density h.space (h.dx u.2.2),Function.comp_apply,commutator]
  ring

theorem residual_bound : ∃ C ≥ B, ∀ j, ∀ u : Point V, u.1 ∈ Icc 0 T →
    ‖kineticResidual e a σ (regularize m h.positive f j)
      (regularize m h.positive G j) u‖ ≤ C := by
  obtain ⟨K,hK,hb⟩ := correction_bound m ((1,0,0) : Point V)
  have hT := h.positive
  have hB := h.nonneg
  let C := B * T + B * (2*B) + 6 / T * (K * B)
  refine ⟨max B C,le_max_left _ _,?_⟩
  intro j u hu
  rw [h.error j hu]
  refine (norm_sub_le _ _).trans ((add_le_add (commutator_bound hT hB h.space h.gradient
    h.transport h.boundX h.boundG h.force hu j) ?_).trans (le_max_right _ C))
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ 6/T by positivity)]
  refine mul_le_mul_of_nonneg_left (hb _ f h.density _ 0 B hB ?_) (by positivity)
  intro y hy
  rw [sub_zero]
  exact h.upper y (inward_closed hT hu j hy).1

theorem trace (hc : ContinuousOn f (Icc 0 T ×ˢ (univ : Set (Phase V))))
    {u : Point V} (hu : u.1 ∈ Icc 0 T) :
    Tendsto (fun j => regularize m h.positive f j u) atTop (𝓝 (f u)) :=
  smoothAt_trace (radius_pos h.positive) (radius_limit T) h.density.aestronglyMeasurable
    (hc u ⟨hu,mem_univ _⟩) _ (inward_dist hu)
    (fun j => ball_subset_closedBall.trans (inward_closed h.positive hu j))

theorem limits (hc : ContinuousOn f (Icc 0 T ×ˢ (univ : Set (Phase V)))) :
    ∀ᵐ u ∂m, u.1 ∈ Icc 0 T →
      Tendsto (fun j => regularize m h.positive G j u) atTop (𝓝 (G u)) ∧
      Tendsto (fun j => kineticResidual e a σ (regularize m h.positive f j)
        (regularize m h.positive G j) u) atTop (𝓝 0) := by
  filter_upwards [smoothAt_lebesgue (radius_pos h.positive) (radius_limit T) h.gradient,
    commutator_limit h.positive h.space h.gradient h.transport] with u hg hr
  intro hu
  refine ⟨hg _ (inward_dist hu),?_⟩
  have ht := correction_limit (radius_pos h.positive) (radius_limit T) h.density
    (hc u ⟨hu,mem_univ _⟩) _ (inward_dist hu) (inward_closed h.positive hu) (1,0,0)
  simp_rw [fun j => h.error j hu]
  simpa only [mul_zero,sub_zero] using (hr hu).sub (ht.const_mul (6/T))

theorem approximation {μ : Measure (Phase V)} [SigmaFinite μ]
    {q : ℝ → Phase V → ℝ} {S : ℝ → Phase V → V}
    (hac : cylinder μ T ≪ m)
    (hc : ContinuousOn f (Icc 0 T ×ˢ (univ : Set (Phase V))))
    (hf : ∀ s ∈ Icc 0 T, ∀ z, f (s,z) = q s z)
    (hg : ∀ᵐ u ∂cylinder μ T, G u = q u.1 u.2 • S u.1 u.2) :
    ∃ C Q D, Approximation μ e a q S σ T C Q D := by
  obtain ⟨C,hC,hb⟩ := h.residual_bound
  refine ⟨C,regularize m h.positive f,regularize m h.positive G,h.profile,h.nonneg.trans hC,
    fun j s hs z => (le_abs_self _).trans ((h.value_bound j (u := (s,z)) hs).trans hC),
    fun j s _ z => (h.gradient_bound j (s,z)).trans hC,fun j =>
      (cylinder_time μ T).mono fun u hu => hb j u hu,?_,?_⟩
  · intro s hs
    exact ae_of_all _ fun z => hf s hs z ▸ h.trace hc (u := (s,z)) hs
  · filter_upwards [cylinder_time μ T,hac.ae_le (h.limits hc),hg] with u hu hl hS
    have hq : f u = q u.1 u.2 := hf u.1 hu u.2
    exact ⟨hq ▸ h.trace hc hu,hS ▸ (hl hu).1,(hl hu).2⟩

end KineticData
end
end JabinWang.JFA
