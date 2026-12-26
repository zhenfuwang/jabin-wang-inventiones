import JabinWang.JointUniqueness
import JabinWang.InteriorTime

/-!
# Compatibility of the continuous joint laws on shorter slabs

Restriction preserves all essential limits, even the one-sided limit at
the new right endpoint. A countable exhaustion therefore gives a single
jointly measurable representative on the half-open interval.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {N d : ℕ} {ρ q p : ℝ → (Fin N → Cell d) → ℝ} {u t : ℝ}

theorem JointLimit.restrict (h : JointLimit ρ q t) (hut : u ≤ t) : JointLimit ρ q u := by
  have hi : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc_right hut
  refine ⟨h.measurable, h.nonneg, fun s hs => h.mass s (hi hs), ?_⟩
  intro s hs φ hφ hb
  exact (h.limit s (hi hs) φ hφ hb).mono_left
    (inf_le_inf_left _ (ae_mono (Measure.restrict_mono hi le_rfl)))

/-- Agreement at each time in the intersection of two intervals. -/
theorem JointLimit.overlap (h : JointLimit ρ q t) (h' : JointLimit ρ p u)
    (ht : 0 < t) (hu : 0 < u) {s : ℝ} (hs : s ∈ Icc 0 t) (hs' : s ∈ Icc 0 u) :
    q s =ᵐ[Measure.pi (fun _ => torusVolume d)] p s := by
  rcases le_total t u with hle | hle
  · exact h.unique (h'.restrict hle) ht s hs
  · exact (h.restrict hle).unique h' hu s hs'

theorem JointLimit.congr (h : JointLimit ρ q t) (hm : Measurable (Function.uncurry p))
    (hp : ∀ s x, 0 ≤ p s x)
    (he : ∀ s ∈ Icc 0 t, p s =ᵐ[Measure.pi (fun _ => torusVolume d)] q s) :
    JointLimit ρ p t := by
  refine ⟨hm, hp, fun s hs => (integral_congr_ae (he s hs)).trans (h.mass s hs), ?_⟩
  intro s hs φ hφ hb
  have hh : (∫ x, p s x * φ x ∂Measure.pi fun _ => torusVolume d) =
      ∫ x, q s x * φ x ∂Measure.pi fun _ => torusVolume d :=
    integral_congr_ae ((he s hs).mul (ae_eq_refl φ))
  rw [hh]
  exact h.limit s hs φ hφ hb

/-- Use a measurable choice of a covering interval. Uniqueness of
the essential limits identifies the result on every shorter slab. -/
theorem exists_interior_jointLimit (ht : 0 < t)
    (h : ∀ u ∈ Ioo 0 t, ∃ q, JointLimit ρ q u) :
    ∃ q, ∀ u ∈ Ioo 0 t, JointLimit ρ q u := by
  classical
  have hc : t ∈ closure (Ioo 0 t) := by
    rw [closure_Ioo ht.ne]
    exact right_mem_Icc.mpr ht.le
  obtain ⟨a, ha, hat⟩ := mem_closure_iff_seq_limit.mp hc
  choose Q hQ using fun n => h (a n) (ha n)
  let P : ℝ → ℕ → Prop := fun s n => s ≤ a n ∨ t ≤ s
  have hx (s) : ∃ n, P s n := by
    rcases lt_or_ge s t with hs | hs
    · obtain ⟨n, hn⟩ := (hat.eventually (lt_mem_nhds hs)).exists
      exact ⟨n, Or.inl (le_of_lt hn)⟩
    · exact ⟨0, Or.inr hs⟩
  let j := fun s => Nat.find (hx s)
  let q := fun s => Q (j s) s
  have hm : Measurable j := measurable_find hx fun n => measurableSet_Iic.union measurableSet_Ici
  have hqm : Measurable (Function.uncurry q) := by
    have h' : Measurable (fun z : (ℝ × (Fin N → Cell d)) × ℕ => Q z.2 z.1.1 z.1.2) :=
      measurable_from_prod_countable_left fun n => (hQ n).measurable
    exact h'.comp (measurable_id.prodMk (hm.comp measurable_fst))
  refine ⟨q, fun u hu => ?_⟩
  obtain ⟨p, hp⟩ := h u hu
  refine hp.congr hqm (fun s => (hQ (j s)).nonneg s) ?_
  intro s hs
  have hsu : s ≤ a (j s) := (Nat.find_spec (hx s)).resolve_right (hs.2.trans_lt hu.2).not_ge
  exact (hQ _).overlap hp (ha _).1 hu.1 ⟨hs.1, hsu⟩ hs

/-- Local continuity and the same exceptional set convention as for
a single closed slab. -/
theorem jointLimit_interior_continuous (h : ∀ u ∈ Ioo 0 t, JointLimit ρ q u)
    {φ : (Fin N → Cell d) → ℝ} (hm : Measurable φ) (hb : ∃ C, ∀ x, |φ x| ≤ C) :
    ContinuousOn (fun s => ∫ x, q s x * φ x ∂Measure.pi (fun _ => torusVolume d))
      (Ico 0 t) := by
  intro s hs
  obtain ⟨u, hsu, hut⟩ := exists_between hs.2
  have hu := hs.1.trans_lt hsu
  refine ((h u ⟨hu, hut⟩).continuous hu hm hb s ⟨hs.1, hsu.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsu)]
    with v hv hvu
  exact ⟨hv.1, le_of_lt hvu⟩

end JabinWang
