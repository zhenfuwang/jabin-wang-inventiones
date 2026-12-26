import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time primitives in the weak formulation

Exchanging the time integrals moves a primitive from the source term to the test function.
This uses only integrability of both functions on the time interval.
-/

namespace JabinWang

open MeasureTheory Set

/-- Pairing a forward primitive with a test function equals pairing the source with the
backward primitive of the test function. -/
theorem integral_past_future {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    (∫ s in (0 : ℝ)..t, (∫ q in (0 : ℝ)..s, f q) * g s) =
      ∫ q in (0 : ℝ)..t, f q * (∫ s in q..t, g s) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let F (q s : ℝ) := if q < s then f q * g s else 0
  have hfi : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf
  have hgi : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hg
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
      measurableSet_lt measurable_fst measurable_snd
    simpa only [Set.indicator, Set.mem_setOf_eq, F, Function.uncurry] using
      (hfi.mul_prod hgi).indicator hmeas
  have hmem : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) t := ae_restrict_mem measurableSet_Ioc
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  calc
    _ = ∫ s, ∫ q, F q s ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hmem] with s hs
      have he : Iio s ∩ Ioc (0 : ℝ) t = Ioo 0 s := by
        ext x
        simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hs.2⟩⟩
      have heF : (fun q => F q s) = (Iio s).indicator (fun q => f q * g s) := by
        funext q
        simp [F, Set.indicator]
      rw [heF, integral_indicator measurableSet_Iio, intervalIntegral.integral_of_le hs.1.le]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Iio, he,
        restrict_Ioo_eq_restrict_Ioc, integral_mul_const]
    _ = ∫ q, ∫ s, F q s ∂μ ∂μ := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hmem] with q hq
      have he : Ioi q ∩ Ioc (0 : ℝ) t = Ioc q t := by
        ext x
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hq.1.trans h.1, h.2⟩⟩
      have heF : (fun s => F q s) = (Ioi q).indicator (fun s => f q * g s) := by
        funext s
        simp [F, Set.indicator]
      rw [heF, integral_indicator measurableSet_Ioi, intervalIntegral.integral_of_le hq.2]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Ioi, he, integral_const_mul]

end JabinWang
