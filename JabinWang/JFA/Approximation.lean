import JabinWang.JFA.SmoothLog

/-!
# Convergence of smooth reference profiles

Uniform estimates are imposed on the density, the first velocity
derivative and the error in the kinetic equation. There is no separate
uniform bound on the individual second derivatives.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {d : ℕ}
  {μ : Measure (Phase V)} [SigmaFinite μ] {T t σ B : ℝ}
  {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {G S a : ℝ → Phase V → V}
  {Q : ℕ → Point V → ℝ} {D : ℕ → Point V → V}

/-- Approximation of a strong solution of the kinetic equation.
Convergence of the values is required at the traces, convergence of the
derivatives and of the equation errors only almost everywhere. -/
structure Approximation (μ : Measure (Phase V)) (e : OrthonormalBasis (Fin d) ℝ V)
    (a : ℝ → Phase V → V) (q : ℝ → Phase V → ℝ) (S : ℝ → Phase V → V)
    (σ T B : ℝ) (Q : ℕ → Point V → ℝ) (D : ℕ → Point V → V) : Prop where
  smooth : ∀ j, SmoothProfile (Q j) (D j)
  bounded : 0 ≤ B
  upper : ∀ j, ∀ s ∈ Icc 0 T, ∀ z, Q j (s,z) ≤ B
  gradient : ∀ j, ∀ s ∈ Icc 0 T, ∀ z, ‖D j (s,z)‖ ≤ B
  residual : ∀ j, ∀ᵐ u ∂cylinder μ T, ‖kineticResidual e a σ (Q j) (D j) u‖ ≤ B
  trace : ∀ s ∈ Icc 0 T, ∀ᵐ z ∂μ, Tendsto (fun j => Q j (s,z)) atTop (𝓝 (q s z))
  limit : ∀ᵐ u ∂cylinder μ T, Tendsto (fun j => Q j u) atTop (𝓝 (q u.1 u.2)) ∧
    Tendsto (fun j => D j u) atTop (𝓝 (q u.1 u.2 • S u.1 u.2)) ∧
    Tendsto (fun j => kineticResidual e a σ (Q j) (D j) u) atTop (𝓝 0)

omit [SigmaFinite μ] in
theorem residual_measurable {q : Point V → ℝ} {g : Point V → V}
    (h : SmoothProfile q g) (e : OrthonormalBasis (Fin d) ℝ V)
    (ha : Measurable (Function.uncurry a)) (σ : ℝ) :
    Measurable (kineticResidual e a σ q g) := by
  have hc : Continuous (streaming q) :=
    (h.smooth.continuous_fderiv (by simp)).clm_apply
      (continuous_const.prodMk (continuous_snd.snd.prodMk continuous_const))
  have hd : Continuous (divV e g) := by
    refine continuous_finset_sum _ fun i _ => ?_
    have hi : ContDiff ℝ ∞ (fun u => ⟪e i,g u⟫) := contDiff_const.inner ℝ h.gradient
    exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hc.measurable.add (continuous_inner.measurable.comp
    (h.gradient.continuous.measurable.prodMk ha))).sub (hd.measurable.const_mul _)

/-- Scaled equation error for the logarithmic test. -/
def logError (e : OrthonormalBasis (Fin d) ℝ V) (a : ℝ → Phase V → V) (σ : ℝ)
    (n : ℕ) (q : Point V → ℝ) (g : Point V → V) (u : Point V) :=
  kineticResidual e a σ q g u / (q u + level n)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem cylinder_mono (μ : Measure (Phase V)) [SigmaFinite μ] (ht : t ≤ T) :
    cylinder μ t ≤ cylinder μ T := by
  rw [cylinder_eq, cylinder_eq]
  exact Measure.restrict_mono (prod_mono (Icc_subset_Icc_right ht) (Subset.refl _)) le_rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem cylinder_time (μ : Measure (Phase V)) [SigmaFinite μ] (T : ℝ) :
    ∀ᵐ u ∂cylinder μ T, u.1 ∈ Icc 0 T := by
  rw [cylinder_eq]
  exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun _ h => h.1

namespace Approximation

variable (h : Approximation μ e a q S σ T B Q D)
include h

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem log_limit (hq : ∀ s ∈ Icc 0 T, Density μ (q s)) (n : ℕ) :
    ∀ᵐ u ∂cylinder μ T,
      Tendsto (fun j => logGradient n (Q j) (D j) u) atTop
        (𝓝 (regularScore q S n u.1 u.2)) ∧
      Tendsto (fun j => logError e a σ n (Q j) (D j) u) atTop (𝓝 0) := by
  filter_upwards [h.limit, cylinder_time μ T] with u hu ht
  have hpos := raised_pos (hq u.1 ht) n u.2
  have hn : q u.1 u.2 + level n ≠ 0 := hpos.ne'
  constructor
  · have hl := ((hu.1.add_const (level n)).inv₀ hn).smul hu.2.1
    simpa only [regularScore,raisedScore,raised,div_eq_inv_mul,logGradient,smul_smul] using hl
  · simpa [logError] using hu.2.2.div (hu.1.add_const (level n)) hn

omit [SigmaFinite μ] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem logError_bound (n j : ℕ) : ∀ᵐ u ∂cylinder μ T,
    ‖logError e a σ n (Q j) (D j) u‖ ≤ B / level n := by
  filter_upwards [h.residual j] with u hu
  rw [logError,norm_div,Real.norm_of_nonneg ((h.smooth j).positive n u).le]
  exact div_le_div₀ h.bounded hu (level_pos n) (le_add_of_nonneg_left ((h.smooth j).nonneg u))

end Approximation

variable {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [FiniteDimensional ℝ Y] [BorelSpace Y]
  {m : Measure Y} [SigmaFinite m] {X : Coordinates ι Y V} {p : ℝ → Y → ℝ}

/-- Projecting onto a single site preserves null sets for volume. -/
def Projects (X : Coordinates ι Y V) (m : Measure Y) (μ : Measure (Phase V)) :=
  ∀ i, Measure.QuasiMeasurePreserving (X.read i) m μ

omit [SigmaFinite μ] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem projects_one (μ : Measure (Phase V)) : Projects (single V) μ μ :=
  fun _ => Measure.QuasiMeasurePreserving.id _

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem projects_particles (μ : Measure (Phase V)) [SigmaFinite μ] (N : ℕ) :
    Projects (particles N V) (iid μ N) μ :=
  fun i => Measure.quasiMeasurePreserving_eval (fun _ : Fin N => μ) i

theorem Projects.flow (hx : Projects X m μ) (p : ℝ → Y → ℝ) (ht : t ≤ T) (i : ι) :
    Measure.QuasiMeasurePreserving (X.view i) (JFA.flow m p t) (cylinder μ T) := by
  have hm := (X.view i).continuous.measurable
  refine ⟨hm, ((flow_ac m p t).map hm).trans ?_⟩
  refine Measure.AbsolutelyContinuous.trans ?_
    (Measure.absolutelyContinuous_of_le (cylinder_mono μ ht))
  change (Measure.map (Prod.map id (X.read i)) ((volume.restrict (Icc (0:ℝ) t)).prod m)) ≪ _
  rw [← Measure.map_prod_map _ _ measurable_id (hx i).measurable, Measure.map_id]
  exact Measure.AbsolutelyContinuous.rfl.prod (hx i).absolutelyContinuous

omit [BorelSpace V] [FiniteDimensional ℝ V] [SigmaFinite μ] [FiniteDimensional ℝ Y]
  [BorelSpace Y] [SigmaFinite m] in
theorem Projects.pairing (hx : Projects X m μ) (p : ℝ → Y → ℝ) (t : ℝ) (i : ι) :
    Measure.QuasiMeasurePreserving (X.read i) (laws m p t) μ :=
  ⟨(hx i).measurable,((withDensity_absolutelyContinuous m _).map
    (hx i).measurable).trans (hx i).absolutelyContinuous⟩

end
end JabinWang.JFA
