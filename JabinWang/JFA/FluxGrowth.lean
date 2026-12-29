import JabinWang.JFA.KineticPDE

/-!
# Entropy dissipation controls the growth of the velocity flux

A bounded drift and finite Fisher dissipation imply the weighted
integrability required when the spatial cutoff is removed. There is no
integrability assumption on the score at zero diffusivity.
-/

namespace JabinWang.JFA
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {ι Y V : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Coordinates ι Y V}
  {p : ℝ → Y → ℝ} {U b : ℝ → Y → ι → V} {M τ T : ℝ}

theorem CanonicalFrame.velocity_growth (hx : CanonicalFrame X)
    (hM : 0 ≤ M) (hτ : 0 ≤ τ) (w : ℝ × Y) (hb : ∀ i, ‖b w.1 w.2 i‖ ≤ M) :
    ‖X.velocity b U τ w‖ / (1 + ‖w‖) ≤
      1 + Fintype.card ι * (M+τ) + fisher τ U w.1 w.2 := by
  have h (i) : ‖b w.1 w.2 i - τ • U w.1 w.2 i‖ ≤ M + τ + τ * ‖U w.1 w.2 i‖^2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hτ]
    nlinarith only [hb i,mul_nonneg hτ (sq_nonneg (‖U w.1 w.2 i‖ - 1)),
      mul_nonneg hτ (norm_nonneg (U w.1 w.2 i))]
  have hu := (hx.growth w.2 (fun i => b w.1 w.2 i - τ • U w.1 w.2 i)).trans
    (add_le_add (show ‖w.2‖ ≤ ‖w‖ by rw [Prod.norm_def]; exact le_max_right _ _)
      (Finset.sum_le_sum (fun i _ => h i)))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
  have hf : 0 ≤ fisher τ U w.1 w.2 := dissipation_nonneg hτ _ _
  rw [div_le_iff₀ (by positivity),Coordinates.velocity,Prod.norm_def,norm_one]
  refine max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le
      (by exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) hf)
      (le_add_of_nonneg_right (norm_nonneg _))
  · change ‖X.move _ _‖ ≤ _
    unfold fisher dissipation at hf ⊢
    nlinarith only [hu,mul_nonneg hf (norm_nonneg w),
      mul_nonneg (show 0 ≤ (Fintype.card ι : ℝ) * (M+τ) by positivity) (norm_nonneg w)]

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  {m : Measure Y} [SigmaFinite m] {t : ℝ}

namespace FluxScore

variable (h : FluxScore X m p U τ T)

include h

omit [SigmaFinite m] [FiniteDimensional ℝ Y] in
theorem velocity (hb : ∀ i, Measurable (fun w : ℝ × Y => b w.1 w.2 i))
    : Measurable (X.velocity b U τ) := by
  have hu : Measurable (fun w : ℝ × Y => fun i => b w.1 w.2 i - τ • U w.1 w.2 i) :=
    measurable_pi_lambda _ fun i => (hb i).sub (measurable_const.smul (h.measurable i))
  exact measurable_const.prodMk (X.continuous_move.measurable.comp (measurable_snd.prodMk hu))

omit [BorelSpace Y] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] in
theorem fisher_flow (hp : DensityPath m p T) (hτ : 0 ≤ τ) (ht : t ∈ Icc 0 T)
    (hf : PathIntegrable (laws m p) (fisher τ U) T) :
    Integrable (Function.uncurry (fisher τ U)) (flow m p t) :=
  (hp.restrict ht.2).of_nonneg
    (Finset.measurable_sum (f := fun j (w : ℝ × Y) => τ * ‖U w.1 w.2 j‖ ^ 2)
      Finset.univ (fun j _ => ((h.measurable j).norm.pow_const 2).const_mul _))
    (fun w => dissipation_nonneg hτ (U w.1) w.2) ht.1 (hf.restrict ht)

theorem growth (hx : CanonicalFrame X) (hp : DensityPath m p T) (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hτ : 0 ≤ τ)
    (hb : ∀ i, Measurable (fun w : ℝ × Y => b w.1 w.2 i))
    (hu : ∀ s ∈ Icc 0 T, ∀ y i, ‖b s y i‖ ≤ M)
    (hf : PathIntegrable (laws m p) (fisher τ U) T) :
    Integrable (fun w => ‖X.velocity b U τ w‖ / (1 + ‖w‖)) (flow m p T) := by
  haveI := hp.finite
  have hi := h.fisher_flow hp hτ (right_mem_Icc.mpr hT) hf
  have hm : Measurable (fun w => ‖X.velocity b U τ w‖ / (1 + ‖w‖)) :=
    (h.velocity hb).norm.div (measurable_const.add measurable_id.norm)
  refine ((integrable_const (1 + Fintype.card ι * (M+τ))).add hi).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [flow_time m p T] with w hw
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖X.velocity b U τ w‖ / (1+‖w‖))]
  exact hx.velocity_growth hM hτ w (hu _ hw _)

end FluxScore

omit [SigmaFinite m] in
theorem compact_direction {A : ℝ × Y → ℝ × Y} {ψ : ℝ × Y → ℝ} {ν : Measure (ℝ × Y)}
    (hm : Measurable A) (ha : Integrable (fun w => ‖A w‖ / (1+‖w‖)) ν)
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun w => fderiv ℝ ψ w (A w)) ν := by
  have hc := hd.continuous_fderiv (by simp)
  obtain ⟨D,hD⟩ := ((hs.fderiv ℝ).norm.mul_right
    (f' := fun w => 1 + ‖w‖)).exists_bound_of_continuous
      (hc.norm.mul (continuous_const.add continuous_id.norm))
  have he : Continuous (fun p : ((ℝ × Y) →L[ℝ] ℝ) × (ℝ × Y) => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (ha.const_mul D).mono' (he.measurable.comp
    (hc.measurable.prodMk hm)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  refine ((fderiv ℝ ψ w).le_opNorm _).trans ?_
  have hh := (le_abs_self _).trans (hD w)
  change ‖fderiv ℝ ψ w‖ * (1 + ‖w‖) ≤ D at hh
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_right_comm _ _ _).le.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

end
end JabinWang.JFA
