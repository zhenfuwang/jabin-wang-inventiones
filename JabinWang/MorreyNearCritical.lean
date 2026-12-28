import JabinWang.MorreyConeEnergy

/-!
# Gradient integrals for exponents approaching the critical dimension
-/

namespace JabinWang
open MeasureTheory Set Filter Finset Morrey Inviscid
open scoped ENNReal NNReal Topology

namespace Morrey

noncomputable section

variable {m n : ℕ} {q A B C : ℝ} {x : Cell 2}

/-- The exponent descends to dimension two. Its excess cancels the
growth of the Lipschitz constant of the finest cone. -/
def nearExponent (n : ℕ) : ℝ := 2 + ((n : ℝ) + 2)⁻¹

theorem two_lt_near (n) : 2 < nearExponent n := by
  unfold nearExponent
  exact lt_add_of_pos_right _ (by positivity)

theorem coneSlope_excess (hl : 2 ≤ q) (hu : q ≤ nearExponent n) (x : Cell 2) :
    coneSlope n x ^ (q - 2) ≤ 2 := by
  refine (Real.rpow_le_rpow (coneSlope_nonneg n x) (coneSlope_bound n x)
    (sub_nonneg.mpr hl)).trans ?_
  rw [show 2 * scale n = (2:ℝ)^(n+2) by simp only [scale,pow_add]; ring]
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
    (show q - 2 ≤ ((n:ℝ) + 2)⁻¹ by unfold nearExponent at hu; linarith)).trans_eq ?_
  rw [← Real.rpow_natCast_mul zero_le_two]
  push_cast
  rw [mul_inv_cancel₀ (by positivity),Real.rpow_one]

def conePower (n : ℕ) (q : ℝ) (x : Cell 2) := |coneSlope n x| ^ q

theorem conePower_le (hl : 2 ≤ q) (hu : q ≤ nearExponent n) (x : Cell 2) :
    conePower n q x ≤ 2 * coneSlope n x ^ 2 := by
  have hx := coneSlope_nonneg n x
  rw [conePower,abs_of_nonneg hx]
  rcases hx.eq_or_lt with hz | hp
  · rw [← hz,Real.zero_rpow (by linarith : q ≠ 0)]
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coneSlope_excess hl hu x) (sq_nonneg _))
  rw [← Real.rpow_two,← Real.rpow_add hp,sub_add_cancel]

theorem conePower_nonneg (n q x) : 0 ≤ conePower n q x := Real.rpow_nonneg (abs_nonneg _) _

theorem conePower_integrable (hl : 2 ≤ q) (hu : q ≤ nearExponent n) :
    Integrable (conePower n q) (torusVolume 2) := by
  refine ((coneSlope_integrable n).const_mul 2).mono'
    ((coneSlope_measurable n).abs.pow_const q).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (conePower_nonneg n q x)]
  exact conePower_le hl hu x

theorem conePower_bound (hl : 2 ≤ q) (hu : q ≤ nearExponent n) :
    (∫ x, |conePower n q x| ∂torusVolume 2) ≤ 128 * n := by
  simp only [fun x => abs_of_nonneg (conePower_nonneg n q x)]
  have h := integral_mono (conePower_integrable hl hu)
    ((coneSlope_integrable n).const_mul 2) (conePower_le hl hu)
  rw [integral_const_mul] at h
  linarith only [coneSlope_energy n,h]

end
end Morrey
end JabinWang
