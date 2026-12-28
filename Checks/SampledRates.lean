import Checks.Theorem4Borel
import JabinWang.Theorem4SampledPartition

/-!
# Sampling can ignore unbounded alterations to every row
-/

namespace JabinWang

open MeasureTheory Set Filter Function SampledRows
open scoped ENNReal Topology

namespace Checks.Sampled

open Empirical Spikes

theorem agreement (a : ℝ) (f : ℝ → ℝ) : Agreement uniform (kernel a f) (Empirical.diagonal a) := by
  refine ⟨invisible uniform a f, ?_⟩
  filter_upwards [(countable_range point).ae_notMem uniform] with x hx
  exact if_neg hx

theorem diagonal_size (a x : ℝ) : SampledRows.size uniform (Empirical.diagonal a) x = ‖a‖ₑ := by
  apply le_antisymm
  · refine (size_le _ _ _).trans (iSup_le fun z => ?_)
    by_cases h : x = z <;> simp [Empirical.diagonal, h]
  · refine le_trans ?_ (le_max_right _ _)
    simp [Empirical.diagonal]

theorem diagonal_rate (a : ℝ) : rate uniform (Empirical.diagonal a) = ‖a‖ₑ := by
  have hm := diagonal_measurable a
  obtain ⟨ψ, _, _, _, he, hr, _⟩ := SampledRows.minimum hm.aemeasurable
    (hm.comp (measurable_id.prodMk measurable_id)).aemeasurable
    (centered_of_all (diagonal_centered uniform a))
  rw [← hr]
  exact BorelRows.rate_of_constant (he.trans (ae_of_all _ (diagonal_size a)))

/-- The pointwise supremum is infinite in almost every row. The intrinsic
rate is exactly the diagonal size, including for a nonzero diagonal. -/
theorem strict (a : ℝ) (ha : 0 ≤ a) (hs : theorem4Gamma a < 1) :
    let K := kernel a slope
    BorelRows.rate uniform K = ⊤ ∧ rate uniform K = ENNReal.ofReal a ∧
    gamma uniform K < 1 ∧ ∀ N, 0 < N →
      partitionFunction uniform K N ≤ 2 / (1 - (gamma uniform K).toReal) := by
  have he := (agreement a slope).rate_eq.trans (diagonal_rate a)
  have hg : gamma uniform (kernel a slope) = BorelRows.gamma uniform (kernel a atom) := by
    rw [gamma, BorelRows.gamma, he, exact_rate]
  have hγ := hg.trans_lt (small_gamma ha hs)
  have hm := Spikes.measurable a (show Measurable slope from measurable_id.sub_const _)
  exact ⟨BorelRows.rate_of_constant (slope_infinite a), by rwa [Real.enorm_eq_ofReal_abs,
    abs_of_nonneg ha] at he, hγ, fun _ hN => theorem4_empirical_ae hm.aemeasurable
      (hm.comp (measurable_id.prodMk measurable_id)).aemeasurable
      (centered_of_all (Spikes.centered a slope_mean)) hγ hN⟩

end Checks.Sampled

end JabinWang
