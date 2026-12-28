import JabinWang.ShiftedRoot

/-!
# A density estimate with a small contribution from bounded values
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

open EnergyTest

variable {N d : ℕ} {k φ : Cell d → ℝ}

theorem shiftedRoot_test (hR : 0 < R) (h : PeriodicTest φ) (hp : ∀ x, 0 ≤ φ x) :
    PeriodicTest (fun x => shiftedRoot R (φ x)) := by
  have hh (x) := add_pos_of_pos_of_nonneg hR (hp x)
  exact ⟨h.1.div ((contDiff_const.add h.1).sqrt fun x => (hh x).ne')
    (fun x => (Real.sqrt_pos.mpr (hh x)).ne'),fun a x => congrArg (shiftedRoot R) (h.2 a x)⟩

theorem shiftedRoot_energy (hR : 0 < R) (h : PeriodicTest φ) (hp : ∀ x, 0 ≤ φ x) (x) :
    energy (fun y => shiftedRoot R (φ y)) x ≤ energy φ x / (R + φ x) := by
  rw [energy,energy,shiftedRoot_sq hR (hp x),add_div,lengthSq,lengthSq,Finset.sum_div]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => shiftedRoot_partial hR h hp j x)

/-- Separate the contribution from the L¹ norm of the field. The
remaining term only sees the shifted density and derivative costs. -/
theorem shifted_pairing (hR : 0 < R) (h : PeriodicTest φ) (hp : ∀ x, 0 ≤ φ x)
    (hk : FormBound k 1) :
    (∫ x, |k x| * φ x ∂torusVolume d) ≤ R * (∫ x, |k x| ∂torusVolume d) +
      cost (fun x => shiftedRoot R (φ x)) := by
  have ht := shiftedRoot_test hR h hp
  have hb := hk.test _ ht
  rw [one_mul] at hb
  refine le_trans ?_ (add_le_add le_rfl hb)
  have hi := hk.integrable.abs
  have hj := (square_test ht).integrable_mul_right hi
  rw [mul_comm R,← integral_mul_const,← integral_add (hi.mul_const R) hj]
  refine integral_mono (h.integrable_mul_right hi) ((hi.mul_const R).add hj) fun x => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (shiftedRoot_majorant hR (hp x)) (abs_nonneg _)

end

end Existence

end JabinWang
