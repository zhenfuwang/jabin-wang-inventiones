import JabinWang.InviscidSlopeLimit
import JabinWang.InviscidEntropyWeight
import JabinWang.TimeAverageMoment

/-!
# Weighted slope approximation under the original particle law

A nonnegative version allows application of the weighted approximation
lemmas. All time-position projections used here agree on each prefix.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter
open scoped Topology

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {t : ℝ}
  {a : ℝ × Cell d → ℝ} {U : ℕ → ℝ × Cell d → ℝ}

theorem EntropyWeight.approximation (h : EntropyWeight ρ t)
    (ha : ∀ s (q : ℝ → (Fin N → Cell d) → ℝ), (∀ r x, 0 ≤ q r x) →
      Integrable (Function.uncurry q) (configurationMeasure (torusVolume d) N s) →
      Integrable (fun z => q z.1 z.2 * Real.log (q z.1 z.2))
        (configurationMeasure (torusVolume d) N s) →
      ∀ i : Fin N, LpApproximation ((particleLaw (jointVolume N d) q s).map (timePosition i)) 1 U a) :
    SlopeLimit ρ U a t := by
  obtain ⟨q,hq,hn,_⟩ := h.toProbabilityData.version
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hp := h.prefix hs.2
  have he := hq.on_prefix hs.2
  rw [jointVolume, hq.law hs.2]
  exact ha s q hn (hp.toProbabilityData.integrable.congr he)
    (hp.entropy.congr (he.mul (he.fun_comp Real.log)))

theorem EntropyWeight.smooth (h : EntropyWeight ρ t) (ha : HasLocalExpMoment a) :
    SlopeLimit ρ (smoothSeq (cellTimeVolume d) a) a t :=
  h.approximation fun _ _ hn hi he i => smoothSeq_weighted i ha.locallyIntegrable ha hn hi he

theorem EntropyWeight.average (h : EntropyWeight ρ t) (ha : HasLocalExpMoment a)
    {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Ioc 0 1) (ht : Tendsto u atTop (𝓝 0)) :
    SlopeLimit ρ (fun n => timeAverage (u n) a) a t :=
  h.approximation fun _ _ hn hi he i => timeAverage_weighted i hu ht ha hn hi he

end JabinWang.Inviscid
