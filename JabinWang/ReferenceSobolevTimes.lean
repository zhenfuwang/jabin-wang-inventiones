import JabinWang.ClosedSobolevSlice

/-!
# All Sobolev exponents on the entire closed time interval
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

open SobolevTrace

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

namespace ReferenceVersion

/-- The original bound holds at every time for the canonical witnesses.
The exceptional sets for the target and auxiliary exponent may differ. -/
theorem bounds_of_ae (h : ReferenceVersion r v T c) (hT : 0 < T)
    (hp : 1 ≤ p) (hM : 0 ≤ M)
    (ha : ∀ᵐ u ∂volume.restrict (Icc 0 T), TorusSobolevAt (r u) p M)
    (h₂ : ∀ᵐ u ∂volume.restrict (Icc 0 T), TorusSobolevAt (r u) 2 L)
    (hs : s ∈ Icc 0 T) : Bounds v s p M := by
  have hev : ∀ᵐ u ∂volume.restrict (Icc 0 T), Bounds v u p M ∧ Bounds v u 2 L := by
    filter_upwards [ha, h₂, h.agree, ae_restrict_mem measurableSet_Icc] with u hu hu' he hut
    have he' : v u =ᵐ[torusVolume d] r u := ae_restrict_of_ae he
    exact ⟨bounds h.joint hp (hu.congr (h.measurable hut) (h.periodic u hut) he'),
      bounds h.joint (by norm_num) (hu'.congr (h.measurable hut) (h.periodic u hut) he')⟩
  obtain ⟨t,ht,hl⟩ := sequence hT hs hev
  exact SobolevTrace.closed h.toTraceReference hs (fun n => (ht n).1) hl hp hM
    (fun n => (ht n).2.1) (fun n => (ht n).2.2)

theorem bounds_at (h : ReferenceVersion r v T c) (hT : 0 < T)
    (hr : TorusReference r T c) (hp : 1 ≤ p) (hM : 0 ≤ M)
    (ha : ∀ᵐ u ∂volume.restrict (Icc 0 T), TorusSobolevAt (r u) p M)
    (hs : s ∈ Icc 0 T) : Bounds v s p M := by
  obtain ⟨L, _, h₂⟩ := hr.spatial 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at h₂
  exact h.bounds_of_ae hT hp hM ha h₂ hs

/-- Uniform bounds on one version simultaneously for every finite p and
every time, including the initial and terminal conditions. -/
theorem sobolev_times (h : ReferenceVersion r v T c) (hT : 0 < T)
    (hr : TorusReference r T c) :
    ∀ q : ℝ, 1 ≤ q → ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, Bounds v s (ENNReal.ofReal q) M := by
  intro q hq
  obtain ⟨M,hM,ha⟩ := hr.spatial q (mem_Ici.mpr hq)
  exact ⟨M, hM, fun _ hs => h.bounds_at hT hr (ENNReal.one_le_ofReal.mpr hq) hM ha hs⟩

/-- The same bound is forced on the originally prescribed initial law,
even though the input norm was only essential in time. -/
theorem initial_sobolev (h : ReferenceVersion r v T c) (hT : 0 < T)
    (hr : TorusReference r T c) (hp : 1 ≤ p) (hM : 0 ≤ M)
    (ha : ∀ᵐ u ∂volume.restrict (Icc 0 T), TorusSobolevAt (r u) p M) :
    TorusSobolevAt (r 0) p M := by
  have h₀ := h.bounds_at hT hr hp hM ha (left_mem_Icc.mpr hT.le)
  exact h₀.sobolev.congr hr.measurable.of_uncurry_left hr.periodic
    (ae_restrict_of_ae h.initial.symm)

end ReferenceVersion

end JabinWang
