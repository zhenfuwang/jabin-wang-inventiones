import JabinWang.ShearLogBarrier

/-!
# A family of nonnegative periodic potentials including the logarithm
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

def ceiling (m : ℕ) : ℝ := 1 + 2 * (m:ℝ)

theorem ceiling_pos (m : ℕ) : 0 < ceiling m := by unfold ceiling; positivity

theorem shifted_le (hδ : δ ∈ Ioc (0:ℝ) 1) (y : Cell m) :
    shifted δ y ≤ ceiling m := add_le_add hδ.2 (square_le y)

/-- The normalization by the exponent gives the same Poisson source
at zero and at nonzero exponents. Subtracting the value at the upper
bound makes the test nonnegative even at negative exponents. -/
def potential (δ s : ℝ) : Cell m → ℝ :=
  if s = 0 then logBarrier δ else
    s⁻¹ • (barrier δ s + (fun _ => -((ceiling m) ^ (-s))))

theorem potential_eq (hs : s ≠ 0) (δ : ℝ) (y : Cell m) :
    potential δ s y = (barrier δ s y - (ceiling m) ^ (-s)) / s := by
  simp only [potential,if_neg hs,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    sub_eq_add_neg,div_eq_inv_mul]

theorem potential_nonneg (hδ : δ ∈ Ioc (0:ℝ) 1) (s : ℝ) (y : Cell m) :
    0 ≤ potential δ s y := by
  rcases lt_trichotomy s 0 with h|h|h
  · rw [potential_eq h.ne]
    exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (rpow_le_rpow (shifted_pos hδ.1 _).le (shifted_le hδ _)
        (neg_nonneg.mpr h.le))) h.le
  · simpa only [h,potential,if_pos rfl] using logBarrier_nonneg hδ y
  rw [potential_eq h.ne']
  exact div_nonneg (sub_nonneg.mpr (rpow_le_rpow_of_nonpos
    (shifted_pos hδ.1 _) (shifted_le hδ _) (neg_nonpos.mpr h.le))) h.le

theorem potential_test (m : ℕ) (hδ : 0 < δ) (s : ℝ) :
    PeriodicTest (potential (m := m) δ s) := by
  unfold potential
  split
  · exact logBarrier_test m hδ
  exact (periodicTestSpace m).smul_mem _ ((periodicTestSpace m).add_mem
    (barrier_test m hδ s) (show PeriodicTest (fun _ : Cell m => -(ceiling m ^ (-s))) from
      ⟨contDiff_const,fun _ _ => rfl⟩))

theorem potential_partial (hδ : 0 < δ) (s : ℝ) (i : Fin m) :
    cellPartial i (potential δ s) =
      (-1:ℝ) • (fun y => barrier δ (s+1) y * cellPartial i (shifted δ) y) := by
  by_cases hs : s = 0
  · rw [hs,potential,if_pos rfl,zero_add,logBarrier_partial hδ]
  have ht := barrier_test m hδ s
  have hc : PeriodicTest (fun _ : Cell m => -(ceiling m ^ (-s))) :=
    ⟨contDiff_const,fun _ _ => rfl⟩
  have ha : PeriodicTest (barrier (m := m) δ s + (fun _ => -(ceiling m ^ (-s)))) :=
    (periodicTestSpace m).add_mem ht hc
  have hz : cellPartial i (fun _ : Cell m => -(ceiling m ^ (-s))) = 0 := by
    ext x
    simp [cellPartial]
  rw [potential,if_neg hs,ha.partial_smul,ht.partial_add hc,hz,add_zero,
    barrier_partial hδ,smul_smul,mul_neg,inv_mul_cancel₀ hs]

theorem potential_lap (hδ : 0 < δ) (s : ℝ) (y : Cell m) :
    -lap (potential δ s) y = k ^ 2 * source δ s y := by
  by_cases hs : s = 0
  · rw [hs,potential,if_pos rfl,logBarrier_source hδ]
  have he : lap (potential δ s) y = s⁻¹ * lap (barrier δ s) y := by
    rw [lap,lap,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht : cellPartial i (potential δ s) = s⁻¹ • cellPartial i (barrier δ s) := by
      rw [potential_partial hδ,barrier_partial hδ,smul_smul,mul_neg,inv_mul_cancel₀ hs]
    rw [ht,((barrier_test m hδ s).partial i).partial_smul]
    rfl
  rw [he,← mul_neg,lap_source hδ]
  field_simp

end Shear.Green

end

end JabinWang
