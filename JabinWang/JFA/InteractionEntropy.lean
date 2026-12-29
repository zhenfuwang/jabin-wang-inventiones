import JabinWang.JFA.ScoreMoments
import JabinWang.PopulationEntropy
import JabinWang.DensityImage

/-!
# Entropy control of the two kinetic error terms

At the particle level, use Theorem 3 after rescaling and changing measure.
At the Vlasov level, use tensor powers of the comparison law and send the
sample size to infinity. The diagonal correction then disappears. This
avoids a small-entropy restriction in the weak-strong estimate.
-/

namespace JabinWang.JFA

open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

/-- The same rate controls the two comparisons. -/
def rate (M δ θ : ℝ) := 2 * ratio M (slope δ θ)

theorem rate_eq (M δ θ : ℝ) :
    rate M δ θ = (32 * Real.exp 1 ^ 2 / δ) * M * (1 + Real.log θ) := by
  unfold rate ratio slope
  ring

theorem rate_nonneg {M δ θ : ℝ} (hM : 0 ≤ M) (hd : 0 < δ) (ht : 1 ≤ θ) :
    0 ≤ rate M δ θ := mul_nonneg (by norm_num) (ratio_nonneg hM (slope_pos hd ht).le)

variable {Z X V : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
  {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Z → X}
  {K : X → X → V} {S : Z → V} {M δ θ : ℝ} {N : ℕ}

/-- One change of probability law for a nonnegative observable. -/
theorem tilt_abs {Y : Type*} [MeasurableSpace Y] {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Y → ℝ} {c : ℝ}
    (hd : klDiv Q P ≠ ∞) (hf : Measurable f) (hc : 0 < c)
    (hi : Integrable (fun y => Real.exp (c * |f y|)) P)
    (hb : (∫ y, Real.exp (c * |f y|) ∂P) ≤ 4) :
    Integrable f Q ∧ c * (∫ y, |f y| ∂Q) ≤ (klDiv Q P).toReal + 2 := by
  obtain ⟨p,hm,hp,he,hq,hkl⟩ := finiteKL_density hd
  have hneg : Integrable (fun y => Real.exp (-(c * |f y|))) P := by
    have hma : Measurable (fun y => |f y|) := continuous_abs.measurable.comp hf
    refine hi.mono' (hma.const_mul c).neg.exp.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    exact neg_le_self (by positivity)
  have hu := he.integrable_mul (Φ := fun y => c * |f y|) hi hneg
  have hv := entropy_variational he.nonneg he.mass he.finite hu hi
  have hlog : Real.log (∫ y, Real.exp (c * |f y|) ∂P) ≤ 2 := by
    refine (Real.log_le_log (integral_exp_pos hi) hb).trans ?_
    rw [show (4 : ℝ) = 2 * 2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hq' : Integrable (fun y => c * |f y|) Q := by
    rw [← hq, density_integrable hm he.nonneg]
    exact hu
  have hqa := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') _).mp hq'
  refine ⟨(integrable_norm_iff hf.aestronglyMeasurable).mp hqa, ?_⟩
  rw [← integral_const_mul, ← hkl, (absoluteKL_formula he.nonneg he.mass).2,
    ← hq,density_integral hm he.nonneg]
  exact hv.trans (add_le_add le_rfl hlog)

variable (hK : BoundedForce K M) (hs : VelocityScore μ π S)
  (hex : ExponentialBound μ (fun z => ‖S z‖) δ θ)

include hK hs hex

/-- The finite-N change of measure, before dividing by N. The comparison
law may be correlated and need not be exchangeable. -/
theorem particle_interaction {P : Measure (Fin N → Z)} [IsProbabilityMeasure P]
    (hn : 0 < N) (hd : klDiv P (iid μ N) ≠ ∞) :
    Integrable (remainder μ π K S) P ∧
    (∫ z, |remainder μ π K S z| ∂P) ≤ rate M δ θ * ((klDiv P (iid μ N)).toReal + 2) := by
  let r := ratio M (slope δ θ)
  have ha := (slope_pos hex.positive hex.one_le).le
  have hr : 0 ≤ r := ratio_nonneg hK.nonneg ha
  have hm : Measurable (remainder μ π K S (N := N)) :=
    (measurable_pairSum (fluctuation_measurable hK hs)).div_const _
  have h (c : ℝ) (hc : 0 < c) (hle : c * r ≤ 1/2) :
      Integrable (remainder μ π K S) P ∧
      c * (∫ z, |remainder μ π K S z| ∂P) ≤ (klDiv P (iid μ N)).toReal + 2 := by
    obtain ⟨hi,hb⟩ := exponential_remainder hK hs hex.growth ha hn hc.le
      (hle.trans_lt (by norm_num))
    refine tilt_abs hd hm hc hi (hb.trans ?_)
    have hsq : (c*r)^2 ≤ 1/4 := by nlinarith [mul_nonneg hc.le hr]
    change 2 / (1 - (c*r)^2) ≤ 4
    rw [div_le_iff₀ (by linarith)]
    linarith
  change _ ∧ _ ≤ 2 * r * _
  rcases hr.eq_or_lt with hz | hp
  · have hi := (h 1 one_pos (by rw [← hz]; norm_num)).1
    refine ⟨hi, ?_⟩
    rw [← hz, mul_zero, zero_mul]
    by_contra! hpos
    let D := (klDiv P (iid μ N)).toReal
    have hD : 0 ≤ D := ENNReal.toReal_nonneg
    have hcontr := (h ((D+3) / _) (div_pos (by positivity) hpos)
      (by rw [← hz]; norm_num)).2
    rw [div_mul_cancel₀ _ hpos.ne'] at hcontr
    unfold D at hcontr
    linarith
  · have h2 : 0 < 2*r := by positivity
    obtain ⟨hi,hb⟩ := h _ (inv_pos.mpr h2)
      (by rw [← div_eq_inv_mul,div_le_iff₀ h2]; linarith)
    exact ⟨hi,(inv_mul_le_iff₀ h2).mp hb⟩

/-- The nonlinear force error is the population interaction of the same kernel. -/
theorem population_interaction (hd : klDiv ν μ ≠ ∞) :
    (∫ z, ⟪S z, field ν π K (π z) - field μ π K (π z)⟫ ∂ν) =
      populationInteraction ν (fluctuation μ π K S) := by
  have ha := (slope_pos hex.positive hex.one_le).le
  have hi := hex.growth.integrable_of_finiteKL (fun _ => norm_nonneg _) ha hd
  have hf := populationInteraction_integrable (fluctuation_measurable hK hs)
    (hi.const_mul (2*M)) (ae_of_all _ fun z w => hK.fluctuation_le π S z w)
  rw [populationInteraction, integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards with z
  have hk := hK.field_integrable (μ := ν) hs.position (π z)
  have hg : Integrable (fun w => K (π z) (π w) - field μ π K (π z)) ν :=
    hk.sub (integrable_const _)
  change _ = ∫ w, ⟪S z, K (π z) (π w) - field μ π K (π z)⟫ ∂ν
  rw [integral_inner hg, integral_sub hk (integrable_const _)]
  simp [field]

/-- The force term in the appendix is controlled linearly by the full
relative entropy. The bound holds at all finite entropy levels. -/
theorem vlasov_interaction (hd : klDiv ν μ ≠ ∞) :
    |∫ z, ⟪S z, field ν π K (π z) - field μ π K (π z)⟫ ∂ν| ≤
      rate M δ θ * (klDiv ν μ).toReal := by
  rw [population_interaction hK hs hex hd]
  have hm := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK.nonneg
  have ha := (slope_pos hex.positive hex.one_le).le
  refine (abs_populationInteraction_le (fluctuation_measurable hK hs)
    (fluctuation_centered hK hs) (fun z => mul_nonneg hm (norm_nonneg (S z)))
    (ae_of_all μ fun z w => hK.fluctuation_le π S z w) (hex.growth.const_mul hm)
    (mul_nonneg hm ha) hd).trans_eq ?_
  unfold rate ratio
  ring

end
end JabinWang.JFA
