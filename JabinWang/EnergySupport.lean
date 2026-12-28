import JabinWang.EnergyTest

/-!
# A support-sensitive Sobolev inequality for one level
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace EnergyTest

open Level

variable {d : ℕ} {φ k : Cell d → ℝ} {p q a b A B C : ℝ}

theorem grid_support (hφ : PeriodicTest φ) {U : Set (Cell d)} (hU : MeasurableSet U)
    (hz : ∀ x ∉ U, gridCost φ x = 0) :
    (∫ x, gridCost φ x ∂torusVolume d) ^ 2 ≤
      (torusVolume d).real U * (2 * (d + 1) * cost φ) := by
  let v := U.indicator (fun _ => (1:ℝ))
  have hv (x) : 0 ≤ v x := indicator_nonneg (fun _ _ => zero_le_one) _
  have hi : Integrable v (torusVolume d) := (integrable_const _).indicator hU
  have hp : Integrable (fun x => gridCost φ x ^ 2) (torusVolume d) := by
    refine ((energy_integrable hφ).const_mul (2 * ((d:ℝ) + 1))).mono'
      (hφ.gridCost_continuous.pow 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (grid_sq φ x)
  have he (x) : √(v x) * √(gridCost φ x ^ 2) = gridCost φ x := by
    by_cases hx : x ∈ U
    · simp [v,hx,Real.sqrt_sq (gridCost_nonneg φ x)]
    simp [hz x hx]
  have hb := integral_sqrt_mul_sqrt_le hi hp (ae_of_all _ hv)
    (ae_of_all _ fun _ => sq_nonneg _)
  simp only [he] at hb
  have hu := pow_le_pow_left₀ (integral_nonneg (gridCost_nonneg φ)) hb 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg hv),Real.sq_sqrt (integral_nonneg fun _ =>
    sq_nonneg _)] at hu
  have hf : (∫ x, v x ∂torusVolume d) = (torusVolume d).real U := by
    unfold v
    rw [integral_indicator hU,setIntegral_const,smul_eq_mul,mul_one]
  rw [hf] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  rw [cost,← integral_const_mul]
  exact integral_mono hp ((energy_integrable hφ).const_mul _) (grid_sq φ)

theorem level_sq (hφ : PeriodicTest φ) (hq : Real.HolderConjugate (d:ℝ) q)
    {U S : Set (Cell d)} (hU : MeasurableSet U) (hS : MeasurableSet S)
    (hz : ∀ x ∉ U, gridCost φ x = 0) (ha : 0 ≤ a) (hb : ∀ x ∈ S, a ≤ |φ x|) :
    (a * (torusVolume d).real S ^ q⁻¹) ^ 2 ≤
      (torusVolume d).real U * (2 * (d + 1) * cost φ) := by
  have ht := hφ.level_cost hq hS ha hb
  rw [← hφ.gridCost_integral] at ht
  exact (pow_le_pow_left₀ (by positivity) ht 2).trans (grid_support hφ hU hz)

end EnergyTest

end

end JabinWang
