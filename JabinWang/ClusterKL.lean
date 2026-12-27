import JabinWang.TraceSupremum
import JabinWang.TraceMarginal

/-!
# Relative entropy bounds at a cluster of the original laws

A continuous majorant passes to any essential cluster of probability
densities. The reference in the majorant can be chosen after the
cluster, even at the terminal time. No lower semicontinuity in time
for this particular pair of representatives is assumed.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {p : (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {s t c : ℝ} {B : ℝ → ℝ≥0∞} {δ : ℝ≥0∞}

theorem EssentialCluster.kl_le (h : EssentialCluster ρ p t s) (hn : 0 < N)
    (hs : s ∈ Icc 0 t) (hρ : ProbabilityData ρ t) (hv : ReferenceVersion r v t c)
    (hm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hmass : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hB : ContinuousWithinAt B (Icc 0 t) s)
    (ha : ∀ᵐ u ∂volume.restrict (Icc 0 t), particleKL (torusVolume d) (ρ u) (r u) ≤ B u) :
    particleKL (torusVolume d) p (v s) ≤ B s := by
  by_cases hz : B s = ∞
  · rw [hz]
    exact le_top
  obtain ⟨l, hl, hle, hlim⟩ := h
  have hsub := hle.trans (traceFilter_le t s)
  have hbt := hB.tendsto.mono_left hsub
  have hc : JointConvergence ρ p l :=
    fun φ hφ => hlim φ hφ.1.continuous.measurable hφ.2.2
  have hε : ∀ᶠ u in l, B u < ∞ := hbt.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr hz))
  have hu := hv.limit hn hs hsub hm hp hmass hc
    (B := fun u => (B u).toReal) ((ENNReal.tendsto_toReal hz).comp hbt)
  refine le_trans (EntropyAt.kl (hu ?_) hn hv.toTraceReference hs (ae_of_all _ hp) hmass)
    (ENNReal.ofReal_toReal hz).le
  filter_upwards [hε, hρ.probability.filter_mono (hle.trans inf_le_right),
    hv.agree.filter_mono (hle.trans inf_le_right), ha.filter_mono (hle.trans inf_le_right),
    (show ∀ᶠ u in l, u ∈ Icc 0 t from hsub self_mem_nhdsWithin)] with u hfin hprob he hbound hut
  rw [← particleKL_congr (ae_eq_refl (ρ u)) (show v u =ᵐ[torusVolume d] r u from
    ae_restrict_of_ae he)] at hbound
  obtain ⟨hi, hf⟩ := particleKL_formula hn hprob.1 hprob.2
    (ae_of_all _ (hv.pos hut)) (hv.density u hut).2
  exact ⟨hprob.1, hprob.2, hi.mp (hbound.trans_lt hfin).ne,
    hf.symm.trans_le (ENNReal.toReal_mono hfin.ne hbound)⟩

theorem EssentialCluster.kl_add_le (h : EssentialCluster ρ p t s) (hn : 0 < N)
    (hs : s ∈ Icc 0 t) (hρ : ProbabilityData ρ t) (hv : ReferenceVersion r v t c)
    (hm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hmass : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hδ : δ ≠ ∞) (hB : ContinuousWithinAt B (Icc 0 t) s)
    (ha : ∀ᵐ u ∂volume.restrict (Icc 0 t), particleKL (torusVolume d) (ρ u) (r u) + δ ≤ B u) :
    particleKL (torusVolume d) p (v s) + δ ≤ B s := by
  have hd : δ ≤ B s := by
    obtain ⟨l, hl, hle, _⟩ := h
    exact ge_of_tendsto (hB.tendsto.mono_left (hle.trans (traceFilter_le t s)))
      ((ha.filter_mono (hle.trans inf_le_right)).mono fun _ hu => le_trans le_add_self hu)
  refine (ENNReal.le_sub_iff_add_le_right hδ hd).mp ?_
  exact h.kl_le hn hs hρ hv hm hp hmass (B := fun u => B u - δ)
    (ENNReal.Tendsto.sub hB.tendsto tendsto_const_nhds (Or.inr hδ))
    (ha.mono fun _ hu => ENNReal.le_sub_of_add_le_right hδ hu)

end JabinWang
