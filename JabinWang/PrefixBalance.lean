import JabinWang.MovingPairing
import JabinWang.VersionEstimate
import JabinWang.CompactEntropy

/-!
# Evaluating the time balance at a selected endpoint

At a positive endpoint use the trace filter on the interval to its
left. The selected law is a cluster along this filter, including when
the endpoint is the terminal time. A scalar primitive has a unique
limit whenever its source is integrable on the interval.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology

theorem InteriorBalance.at_cluster {a g : ℝ → ℝ} {s t : ℝ} (h : InteriorBalance a g t)
    (hs : s ∈ Icc 0 t) (ha : IntervalIntegrable a volume 0 s)
    (hg : IntervalIntegrable g volume 0 s) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ traceFilter s s) (hc : Tendsto a l (𝓝 (a s))) :
    a s - a 0 = ∫ u in (0 : ℝ)..s, g u := by
  have hb : WeakTimeBalance a (fun r => ∫ u in (0 : ℝ)..r, g u) s :=
    ⟨ha, g, hg, ae_of_all _ fun _ => rfl, fun _ => h.extend hs.1 hs.2 ha hg⟩
  have ht := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  rw [uIcc_of_le hs.1] at ht
  exact tendsto_nhds_unique_of_eventuallyEq (hc.sub_const _)
    ((ht s (right_mem_Icc.mpr hs.1)).tendsto.mono_left (hl.trans (traceFilter_le s s)))
    ((hb.endpoints hs.1).filter_mono (hl.trans inf_le_right))

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {v : ℝ → Cell d → ℝ} {B : ℝ → ℝ} {t s : ℝ}

theorem ClosedTraces.prefix (h : ClosedTraces ρ q v t B) (hs : s ∈ Ioc 0 t) :
    EssentialCluster ρ (q s) s s := by
  rcases hs.2.eq_or_lt with he | he
  · subst s
    exact h.essential (right_mem_Icc.mpr hs.1.le)
  exact ⟨traceFilter s s, traceFilter_neBot hs.1 (right_mem_Icc.mpr hs.1.le),
    le_rfl, (h.localLimit s ⟨hs.1, he⟩).limit s (right_mem_Icc.mpr hs.1.le)⟩

theorem ClosedTraces.moving_balance (h : ClosedTraces q q v t B)
    (hs : s ∈ Icc 0 t) {φ : ℝ × (Fin N → Cell d) → ℝ} (hφ : MovingConfiguration φ)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 s)
    (hb : InteriorBalance
      (fun u => ∫ x, q u x * φ (u, x) ∂Measure.pi fun _ => torusVolume d) g t) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    (∫ x, q s x * φ (s, x) ∂m) - (∫ x, q 0 x * φ (0, x) ∂m) = ∫ u in (0 : ℝ)..s, g u := by
  intro m
  rcases hs.1.eq_or_lt with hz | hp
  · subst s
    simp
  have hs' := right_mem_Icc.mpr hs.1
  have hn (u) (hu : u ∈ Icc 0 s) := h.mass u (Icc_subset_Icc_right hs.2 hu)
  haveI := particleLaw_finite h.measurable h.nonneg hn
  have hi := (particleLaw_integral (m := m) hs.1 h.measurable h.nonneg
    (continuous_particle_integrable hφ.smooth.continuous)).2
  obtain ⟨l, hl, hle, hlim⟩ := h.prefix ⟨hp, hs.2⟩
  have he := hle.trans (traceFilter_le s s)
  have ht : ∀ᶠ u in l, u ∈ Icc 0 s := he self_mem_nhdsWithin
  refine hb.at_cluster hs hi hg hle (tendsto_moving_pairing (p := q s) (φ := φ) hs' he
    (ht.mono fun u hu => ⟨ae_of_all _ (h.nonneg u), hn u hu⟩)
    hφ.smooth.continuous.continuousOn ?_ ?_)
  · exact fun u _ => ⟨(hφ.slice u).1.continuous.measurable, (hφ.slice u).2.2⟩
  · exact hlim _ (hφ.slice s).1.continuous.measurable (hφ.slice s).2.2

end JabinWang
