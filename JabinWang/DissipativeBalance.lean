import JabinWang.EntropyDefect

/-!
# An integral balance with the exact defect in (8)

The loss of entropy relative to its continuous upper bound appears
as a single function D, common to all logarithmic comparisons. This
form gives a true initial trace as well as the initial-time inequality.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

/-- The upper bound is an integral primitive. The defect records the
difference between this bound and the entropy. -/
structure DissipativeBalance (H D g : ℝ → ℝ) (t : ℝ) : Prop where
  defect : EntropyDefect D t
  balance : IntegralBalance (fun s => H s + D s) g t

namespace DissipativeBalance

variable {H D g : ℝ → ℝ} {s t : ℝ}

theorem increment (h : DissipativeBalance H D g t) (hs : s ∈ Icc 0 t) :
    H s - H 0 + D s = ∫ u in (0 : ℝ)..s, g u := by
  rw [← h.balance.increment s hs, h.defect.initial]
  ring

theorem inequality (h : DissipativeBalance H D g t) (hs : s ∈ Icc 0 t) :
    H s ≤ H 0 + ∫ u in (0 : ℝ)..s, g u := by
  rw [← h.increment hs]
  linarith only [h.defect.nonneg s hs]

theorem continuous_of_continuous_defect (h : DissipativeBalance H D g t)
    (hs : s ∈ Icc 0 t) (hc : ContinuousWithinAt D (Icc 0 t) s) :
    ContinuousWithinAt H (Icc 0 t) s := by
  have ha := (h.balance.ac (hs.1.trans hs.2)).continuousOn
  rw [uIcc_of_le (hs.1.trans hs.2)] at ha
  simpa only [add_sub_cancel_right] using (ha s hs).sub hc

theorem continuous_initial (h : DissipativeBalance H D g t) (ht : 0 ≤ t) :
    ContinuousWithinAt H (Icc 0 t) 0 :=
  h.continuous_of_continuous_defect (left_mem_Icc.mpr ht) (h.defect.continuous_initial ht)

theorem subtract {H' A b : ℝ → ℝ} (h : DissipativeBalance H D g t)
    (ha : IntegralBalance A b t) (he : ∀ s ∈ Icc 0 t, H' s = H s - A s) :
    DissipativeBalance H' D (fun u => g u - b u) t := by
  refine ⟨h.defect, h.balance.integrable.sub ha.integrable, fun s hs => ?_⟩
  have hsub : uIcc 0 s ⊆ uIcc 0 t := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs)
  rw [he s hs, he 0 (left_mem_Icc.mpr (hs.1.trans hs.2)),
    intervalIntegral.integral_sub (h.balance.integrable.mono_set hsub) (ha.integrable.mono_set hsub),
    ← h.balance.increment s hs, ← ha.increment s hs]
  ring

end DissipativeBalance

end JabinWang
