import JabinWang.JFA.CompactProfiles
import Mathlib.Analysis.Calculus.Rademacher

/-!
# The full phase gradient and its norming direction

The phase norm is the maximum of the two Hilbert norms. Its dual norm
is the sum of the two gradient lengths. We construct a measurable
direction attaining that norm, including at critical points.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open InnerProductSpace
open scoped RealInnerProductSpace NNReal ContDiff

section Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E → ℝ}

theorem zero_derivative (hn : ∀ x, 0 ≤ p x) {x} (hx : p x = 0) :
    fderiv ℝ p x = 0 := by
  have h : IsLocalMin p x := Eventually.of_forall fun y => hx.le.trans (hn y)
  exact h.fderiv_eq_zero

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {L : ℝ≥0}

theorem weak_differential (h : LipschitzWith L p) (v : E) :
    WeakPartial μ p (fun x => fderiv ℝ p x v) v := by
  intro φ hφ hc
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  have he : (∫ x, fderiv ℝ p x v * φ x ∂μ) =
      ∫ x, lineDeriv ℝ p x v * φ x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h.ae_differentiableAt] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  rw [he,h.integral_lineDeriv_mul_eq hD hc,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv,map_neg,neg_mul,neg_neg,mul_comm]

end Weak

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (D : Phase V →L[ℝ] ℝ)

def dxVector := (toDual ℝ V).symm (D.comp (ContinuousLinearMap.inl ℝ V V))
def dvVector := (toDual ℝ V).symm (D.comp (ContinuousLinearMap.inr ℝ V V))

theorem dx_pair (v : V) : ⟪dxVector D,v⟫ = D (v,0) := toDual_symm_apply
theorem dv_pair (v : V) : ⟪dvVector D,v⟫ = D (0,v) := toDual_symm_apply

theorem differential_pair (v : Phase V) : D v = ⟪dxVector D,v.1⟫ + ⟪dvVector D,v.2⟫ := by
  rw [dx_pair,dv_pair,← map_add]
  simp

theorem dx_continuous (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Continuous (dxVector (V := V)) :=
  (toDual ℝ V).symm.continuous.comp (continuous_id.clm_comp continuous_const)

theorem dv_continuous (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Continuous (dvVector (V := V)) :=
  (toDual ℝ V).symm.continuous.comp (continuous_id.clm_comp continuous_const)

omit [FiniteDimensional ℝ V] in
theorem normalized_le (x : V) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

omit [FiniteDimensional ℝ V] in
theorem normalized_inner (x : V) : ⟪x,‖x‖⁻¹ • x⟫ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀
    (norm_ne_zero_iff.mpr hx)]

def steepest : Phase V := (‖dxVector D‖⁻¹ • dxVector D, ‖dvVector D‖⁻¹ • dvVector D)

theorem steepest_bound : ‖steepest D‖ ≤ 1 := by
  rw [Prod.norm_def]
  exact max_le (normalized_le _) (normalized_le _)

theorem steepest_value : D (steepest D) = ‖dxVector D‖ + ‖dvVector D‖ := by
  rw [differential_pair]
  simp only [steepest,normalized_inner]

theorem differential_norm : ‖D‖ = ‖dxVector D‖ + ‖dvVector D‖ := by
  apply le_antisymm
  · refine D.opNorm_le_bound (by positivity) fun z => ?_
    rw [Real.norm_eq_abs,differential_pair,add_mul,Prod.norm_def]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))))
  rw [← steepest_value]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    ((D.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (steepest_bound D))))

variable [MeasurableSpace V] [BorelSpace V]

theorem steepest_measurable : Measurable (steepest (V := V)) :=
  (((dx_continuous V).measurable.norm.inv).smul (dx_continuous V).measurable).prodMk
    (((dv_continuous V).measurable.norm.inv).smul (dv_continuous V).measurable)


end
end JabinWang.JFA.Split
