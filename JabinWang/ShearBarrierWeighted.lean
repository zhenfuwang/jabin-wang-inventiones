import JabinWang.ShearFormMoment

/-!
# Uniform inverse square control of the barrier energy
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

variable {m : ℕ} {a b r s t δ C : ℝ} {g u : Cell m → ℝ}

/-- Keep a factor of the regularized barrier on the right. The estimate
then remains useful at the limiting gradient exponent. -/
theorem weighted_partial (hδ : 0 < δ) (hs : 0 ≤ s) (i : Fin m) {y : Cell m}
    (hy : y ∈ testCell m) (hp : 0 < radius y) :
    |cellPartial i (barrier δ s) y| ≤
      s * gradientFactor m * (power 1 y * barrier δ s y) := by
  have hc : barrier δ (s+1) y * radius y ≤ power 1 y * barrier δ s y := by
    rw [power,rpow_neg_one,← div_eq_inv_mul,le_div_iff₀ hp,mul_assoc,← sq,
      ← barrier_step hδ s y]
    exact mul_le_mul_of_nonneg_left
      ((square_lower hy).trans (le_add_of_nonneg_left hδ.le)) (barrier_pos hδ _ _).le
  rw [barrier_partial hδ,Pi.smul_apply,smul_eq_mul,abs_mul,abs_neg,abs_of_nonneg hs,
    abs_mul,abs_of_pos (barrier_pos hδ _ _)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (shifted_partial_bound δ i hy) (barrier_pos hδ _ _).le) hs).trans ?_
  rw [mul_left_comm (barrier _ _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (mul_nonneg hs (sqrt_nonneg _))

theorem weighted_gradient (hm : 0 < m) (hδ : 0 < δ) (hs : 0 ≤ s) :
    ∀ᵐ y ∂torusVolume m, lengthSq (barrier δ s) y ≤
      (m * (s * gradientFactor m)^2) * (power 2 y * barrier δ s y ^ 2) := by
  filter_upwards [radius_regular hm] with y hy
  have hh (i : Fin m) : cellPartial i (barrier δ s) y ^ 2 ≤
      (s * gradientFactor m)^2 * (power 2 y * barrier δ s y ^ 2) := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (weighted_partial hδ hs i hy.1 hy.2) 2
    rwa [sq_abs,mul_pow,mul_pow (power 1 y),power_sq,mul_one] at he
  simpa only [lengthSq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)

theorem weighted_cost (hm : 2 < m) (hδ : 0 < δ) (hs : 0 ≤ s) :
    cost (barrier (m := m) δ s) ≤
      (∫ y, barrier δ s y ^ 2 ∂torusVolume m) +
      (m * (s * gradientFactor m)^2) *
        (∫ y, power 2 y * barrier δ s y ^ 2 ∂torusVolume m) := by
  have hu := barrier_test m hδ s
  have hi := (EnergyTest.square_test hu).integrable_mul_right
    (power_integrable (by omega : 0 < m) (by exact_mod_cast hm : (2:ℝ) < m))
  unfold cost energy
  rw [integral_add (EnergyTest.square_test hu).integrable (lengthSq_integrable hu),
    ← integral_const_mul]
  exact add_le_add le_rfl (integral_mono_ae (lengthSq_integrable hu) (hi.const_mul _)
    (weighted_gradient (by omega) hδ hs))

end Shear

end

end JabinWang
