import JabinWang.JFA.Approximation

/-!
# Dominated convergence for the tested kinetic equation
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- An integrable envelope, measurability, and pointwise convergence
almost everywhere. The limit need not be known measurable in advance. -/
structure DominatedLimit (μ : Measure E) (f : ℕ → E → ℝ) (g : E → ℝ) : Prop where
  measurable : ∀ n, AEStronglyMeasurable (f n) μ
  envelope : ∃ H, Integrable H μ ∧ ∀ n, ∀ᵐ w ∂μ, ‖f n w‖ ≤ H w
  limit : ∀ᵐ w ∂μ, Tendsto (fun n => f n w) atTop (𝓝 (g w))

namespace DominatedLimit
variable {f f' : ℕ → E → ℝ} {g g' : E → ℝ}

theorem add (h : DominatedLimit μ f g) (h' : DominatedLimit μ f' g') :
    DominatedLimit μ (fun n w => f n w + f' n w) (fun w => g w + g' w) := by
  obtain ⟨H,hi,hh⟩ := h.envelope
  obtain ⟨H',hi',hh'⟩ := h'.envelope
  refine ⟨fun n => (h.measurable n).add (h'.measurable n),
    ⟨_,hi.add hi',fun n => ?_⟩,?_⟩
  · filter_upwards [hh n,hh' n] with w hw hw'
    exact (norm_add_le _ _).trans (add_le_add hw hw')
  · filter_upwards [h.limit,h'.limit] with w hw hw'
    exact hw.add hw'

theorem integrable (h : DominatedLimit μ f g) (n : ℕ) : Integrable (f n) μ := by
  obtain ⟨_,hi,hb⟩ := h.envelope
  exact hi.mono' (h.measurable n) (hb n)

theorem integrable_limit (h : DominatedLimit μ f g) : Integrable g μ := by
  obtain ⟨_,hi,hb⟩ := h.envelope
  refine hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop h.measurable h.limit) ?_
  filter_upwards [h.limit,ae_all_iff.mpr hb] with w hw hw'
  exact le_of_tendsto' hw.norm hw'

theorem integral (h : DominatedLimit μ f g) :
    Tendsto (fun n => ∫ w, f n w ∂μ) atTop (𝓝 (∫ w, g w ∂μ)) := by
  obtain ⟨_,hi,hb⟩ := h.envelope
  exact tendsto_integral_of_dominated_convergence _ h.measurable hi hb h.limit

theorem bounded [IsFiniteMeasure μ] (hm : ∀ n, Measurable (f n))
    {B : ℝ} (hb : ∀ n, ∀ᵐ w ∂μ, ‖f n w‖ ≤ B)
    (hl : ∀ᵐ w ∂μ, Tendsto (fun n => f n w) atTop (𝓝 (g w))) : DominatedLimit μ f g :=
  ⟨fun n => (hm n).aestronglyMeasurable,⟨_,integrable_const B,hb⟩,hl⟩

end DominatedLimit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {G : ℕ → E → V} {S A U : E → V} {B M τ σ : ℝ}

theorem dominated_work [IsFiniteMeasure μ]
    (hm : ∀ n, Measurable (G n)) (hb : ∀ n, ∀ᵐ w ∂μ, ‖G n w‖ ≤ B)
    (hl : ∀ᵐ w ∂μ, Tendsto (fun n => G n w) atTop (𝓝 (S w)))
    (ha : Measurable A) (hA : ∀ᵐ w ∂μ, ‖A w‖ ≤ M) :
    DominatedLimit μ (fun n w => ⟪G n w,A w⟫) (fun w => ⟪S w,A w⟫) := by
  refine DominatedLimit.bounded (fun n =>
    continuous_inner.measurable.comp ((hm n).prodMk ha)) (B := B * M) ?_ ?_
  · intro n
    filter_upwards [hb n,hA] with w hw hw'
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hw hw' (norm_nonneg _) ((norm_nonneg _).trans hw))
  · exact hl.mono fun w hw => hw.inner tendsto_const_nhds

theorem dominated_cross [IsFiniteMeasure μ]
    (hm : ∀ n, Measurable (G n)) (hb : ∀ n, ∀ᵐ w ∂μ, ‖G n w‖ ≤ B)
    (hl : ∀ᵐ w ∂μ, Tendsto (fun n => G n w) atTop (𝓝 (S w)))
    (hu : Measurable U) (hi : Integrable (fun w => ‖τ + σ‖ * ‖U w‖) μ) :
    DominatedLimit μ (fun n w => crossDiff τ σ (U w) (G n w))
      (fun w => crossDiff τ σ (U w) (S w)) := by
  refine ⟨fun n => (((hm n).norm.pow_const 2 |>.const_mul σ).sub
    ((continuous_inner.measurable.comp (hu.prodMk (hm n))).const_mul
      (τ + σ))).aestronglyMeasurable,
    ⟨_,(integrable_const (‖σ‖ * B^2)).add (hi.mul_const B), fun n => ?_⟩, ?_⟩
  · filter_upwards [hb n] with w hw
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (norm_nonneg _)
    · change _ ≤ ‖τ + σ‖ * ‖U w‖ * B
      rw [norm_mul,Real.norm_eq_abs ⟪_,_⟫,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hw (norm_nonneg _))) (norm_nonneg _)
  · filter_upwards [hl] with w hw
    exact ((hw.norm.pow 2).const_mul σ).sub
      ((tendsto_const_nhds.inner hw).const_mul (τ + σ))

variable {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] {m : Measure Y} [SigmaFinite m]
  {X : Coordinates ι Y V} {p : ℝ → Y → ℝ} {b u : ℝ → Y → ι → V} {t T : ℝ}

omit [BorelSpace Y] [FiniteDimensional ℝ Y] [SecondCountableTopology V] in
/-- The product of the score and its coefficient is integrable even
if τ = σ = 0 and the velocity score is specified arbitrarily. -/
theorem KineticLaw.integrable_score {D : Boundary Y} (h : KineticLaw X m p b u τ T D)
    (hd : Dissipates m p u τ T) (hσ : σ = 0 ∨ 0 < τ) (ht : t ∈ Icc 0 T) (i : ι) :
    Integrable (fun w => ‖τ + σ‖ * ‖u w.1 w.2 i‖) (flow m p t) := by
  haveI := (h.path.restrict ht.2).finite
  rcases hd.nonneg.eq_or_lt with hz | hτ
  · have h0 := hσ.resolve_right (not_lt.mpr hz.ge)
    simp [← hz,h0]
  let F (w : ℝ × Y) := fisher τ u w.1 w.2
  have hm : Measurable F :=
    Finset.measurable_sum (f := fun j (w : ℝ × Y) => τ * ‖u w.1 w.2 j‖ ^ 2)
      Finset.univ (fun j _ => ((h.measurable j).norm.pow_const 2).const_mul _)
  have hi : Integrable F (flow m p t) := (h.path.restrict ht.2).of_nonneg hm
    (fun w => dissipation_nonneg hτ.le (u w.1) w.2) ht.1 (hd.fisher.restrict ht)
  refine Integrable.const_mul (f := fun w : ℝ × Y => ‖u w.1 w.2 i‖) ?_ _
  refine ((integrable_const (1:ℝ)).add (hi.div_const τ)).mono'
    (h.measurable i).norm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have he : τ * ‖u w.1 w.2 i‖ ^ 2 ≤ fisher τ u w.1 w.2 :=
    Finset.single_le_sum (f := fun j => τ * ‖u w.1 w.2 j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  have hl : ‖u w.1 w.2 i‖ ^ 2 ≤ fisher τ u w.1 w.2 / τ :=
    (le_div_iff₀ hτ).mpr ((mul_comm _ _).le.trans he)
  change _ ≤ 1 + fisher τ u w.1 w.2 / τ
  nlinarith [sq_nonneg (‖u w.1 w.2 i‖ - 1)]

end
end JabinWang.JFA
