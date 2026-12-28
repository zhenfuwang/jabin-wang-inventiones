import JabinWang.InteriorTime
import JabinWang.AlmostEverywhereTime

/-!
# Two-sided bounds for the initial value from compact time tests
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable {p v : ℝ → ℝ} {T C : ℝ}

theorem InteriorBalance.ae_primitive (h : InteriorBalance p v T)
    (hp : IntervalIntegrable p volume 0 T) (hv : IntervalIntegrable v volume 0 T) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), p s - p 0 = ∫ q in (0 : ℝ)..s, v q := by
  refine ae_Icc_of_interior fun s hs => ?_
  have hm : uIcc 0 s ⊆ uIcc 0 T := by
    rw [uIcc_of_le hs.1.le,uIcc_of_le (hs.1.trans hs.2).le]
    exact Icc_subset_Icc_right hs.2.le
  exact h.endpoints hs.1.le hs.2 (hp.mono_set hm) (hv.mono_set hm)

/-- Nonnegativity is needed only almost everywhere. In particular
no terminal value of the original observable is used. -/
theorem InteriorBalance.forward (h : InteriorBalance p v T) (hT : 0 < T)
    (hp : IntervalIntegrable p volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    (hn : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ p s) :
    -(∫ q in (0 : ℝ)..T, v q) ≤ p 0 := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hv left_mem_uIcc
  rw [uIcc_of_le hT.le] at hc
  refine neg_le.mp (le_of_ae_le_Icc (H := fun _ => -p 0) hT
    continuousOn_const.lowerSemicontinuousOn hc ?_ T (right_mem_Icc.mpr hT.le))
  filter_upwards [h.ae_primitive hp hv,hn] with s he hs
  rw [← he]
  linarith

/-- Average the initial trace identity over all prefixes. -/
theorem InteriorBalance.backward (h : InteriorBalance p v T) (hT : 0 < T)
    (hp : IntervalIntegrable p volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    (hC : ∀ s ∈ Icc 0 T, -(∫ q in (0 : ℝ)..s, v q) ≤ C) :
    p 0 ≤ C + T⁻¹ * (∫ q in (0 : ℝ)..T, p q) := by
  have hle : (fun _ => p 0 - C) ≤ᵐ[volume.restrict (Icc 0 T)] p := by
    filter_upwards [h.ae_primitive hp hv,ae_restrict_mem measurableSet_Icc] with s he hs
    linarith [hC s hs]
  have hi := intervalIntegral.integral_mono_ae_restrict hT.le intervalIntegrable_const hp hle
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  rw [add_comm,← sub_le_iff_le_add,le_inv_mul_iff₀ hT]
  exact hi

end

end JabinWang
