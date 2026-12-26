import JabinWang.TerminalTrace

/-!
# Closed-interval estimates with local time tests

Only the terminal slice is assigned by weak compactness. Every earlier
slice is the unique essential limit of the original jointly measurable
density. No continuity at the last time is inferred from local testing.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {N d : ℕ} {ρ q q' : ℝ → (Fin N → Cell d) → ℝ} {v : ℝ → Cell d → ℝ}
  {p : (Fin N → Cell d) → ℝ} {B : ℝ → ℝ} {t c : ℝ}

private theorem lsc_Icc_of_liminf {H G : ℝ → ℝ} (ht : 0 ≤ t)
    (h : LowerSemicontinuousOn H (Ico 0 t)) (he : EqOn G H (Ico 0 t))
    (hp : ∀ s ∈ Ico 0 t, 0 ≤ H s) (hl : G t ≤ liminf H (𝓝[Ico 0 t] t)) :
    LowerSemicontinuousOn G (Icc 0 t) := by
  intro s hs b hb
  rcases hs.2.eq_or_lt with hst | hst
  · subst s
    change {u | b < G u} ∈ 𝓝[Icc 0 t] t
    rw [← Ico_insert_right ht, mem_nhdsWithin_insert]
    have hin : ∀ᶠ u in 𝓝[Ico 0 t] t, u ∈ Ico 0 t := self_mem_nhdsWithin
    have hlow : IsBoundedUnder (· ≥ ·) (𝓝[Ico 0 t] t) H :=
      ⟨0, hin.mono hp⟩
    refine ⟨hb, ?_⟩
    filter_upwards [eventually_lt_of_lt_liminf (hb.trans_le hl) hlow, hin] with u hu hs
    exact show b < G u by rwa [he hs]
  · have hsi : s ∈ Ico 0 t := ⟨hs.1, hst⟩
    have hle : 𝓝[Icc 0 t] s ≤ 𝓝[Ico 0 t] s := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hst)]
        with u hu hus
      exact ⟨hu.1, hus⟩
    rw [he hsi] at hb
    apply hle
    filter_upwards [h s hsi b hb, self_mem_nhdsWithin] with u hu hs
    rwa [he hs]

theorem TerminalCluster.congr (h : TerminalCluster q p t) (he : EqOn q' q (Ico 0 t)) :
    TerminalCluster q' p t := by
  obtain ⟨U, hU, hh⟩ := h
  refine ⟨U, hU, fun φ hφ hb => (hh φ hφ hb).congr' ?_⟩
  filter_upwards [show ∀ᶠ s in (U : Filter ℝ), s ∈ Ico 0 t from hU self_mem_nhdsWithin]
    with s hs
  simp only [he hs]

/-- The choice of terminal slice preserves the equation on every
shorter interval and the original initial law. -/
theorem InteriorJoint.congr (h : InteriorJoint ρ q t) (ht : 0 < t)
    (hm : Measurable (Function.uncurry q')) (hp : ∀ s x, 0 ≤ q' s x)
    (he : EqOn q' q (Ico 0 t)) : InteriorJoint ρ q' t := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    refine (h.localLimit u hu).congr hm hp ?_
    intro s hs
    rw [he (show s ∈ Ico 0 t from ⟨hs.1, hs.2.trans_lt hu.2⟩)]
  · rw [he (left_mem_Ico.mpr ht)]
    exact h.initial
  · have hi : ∀ᵐ s ∂volume.restrict (Icc 0 t), s ∈ Ico 0 t := by
      rw [← restrict_Ico_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ico
    filter_upwards [h.agree, hi] with s hs hst
    rwa [he hst]

/-- A measurable flow with a selected terminal law. Before t it is
weakly continuous against all bounded measurable observables. -/
structure ClosedTraces (ρ q : ℝ → (Fin N → Cell d) → ℝ) (v : ℝ → Cell d → ℝ)
    (t : ℝ) (B : ℝ → ℝ) : Prop extends InteriorJoint ρ q t where
  measurable : Measurable (Function.uncurry q)
  nonneg : ∀ s x, 0 ≤ q s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1
  terminal : TerminalCluster q (q t) t
  lsc : LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (v s)) (Icc 0 t)
  estimate : ∀ s ∈ Icc 0 t, EntropyAt (q s) (v s) (B s)

/-- The estimate holds on the closed interval without an assumed
particle trace at the right endpoint. -/
theorem InteriorJoint.complete (h : InteriorJoint ρ q t) (ht : 0 < t) (hN : 0 < N)
    (hv : TraceReference v t c) (hB : Continuous B) (ha : AEEntropyBound ρ v t B) :
    ∃ q', ClosedTraces ρ q' v t B := by
  have hb := fun s (hs : s ∈ Ico 0 t) => h.estimate ha hv hN hB hs
  obtain ⟨p, hpm, hp, hm, hc, hend, hl⟩ := h.terminal ht hN hv hB hb
  let q' := fun s => if s = t then p else q s
  have he : EqOn q' q (Ico 0 t) := fun s hs => if_neg hs.2.ne
  have he' : q' t = p := if_pos rfl
  have hm' : Measurable (Function.uncurry q') := by
    have hq : Function.uncurry q' = fun z : ℝ × (Fin N → Cell d) =>
        if z.1 = t then p z.2 else q z.1 z.2 := by
      funext z
      simp only [Function.uncurry, q', ite_apply]
    rw [hq]
    exact Measurable.ite ((measurableSet_singleton t).preimage measurable_fst)
      (hpm.comp measurable_snd) (h.measurable ht)
  have hp' (s x) : 0 ≤ q' s x := by
    unfold q'
    split
    · exact hp x
    · exact h.nonneg ht s x
  refine ⟨q', h.congr ht hm' hp' he, hm', hp', ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases hs.2.eq_or_lt with hst | hst
    · rwa [hst, he']
    · rw [he (show s ∈ Ico 0 t from ⟨hs.1, hst⟩)]
      exact h.mass ⟨hs.1, hst⟩
  · rw [he']
    exact hc.congr he
  · refine lsc_Icc_of_liminf ht.le (h.lsc hv hN hb) ?_ (fun _ => h.entropy_nonneg hv hb) ?_
    · intro s hs
      simp only [he hs]
    · rwa [he']
  · intro s hs
    rcases hs.2.eq_or_lt with hst | hst
    · rwa [hst, he']
    · rw [he (show s ∈ Ico 0 t from ⟨hs.1, hst⟩)]
      exact hb s ⟨hs.1, hst⟩

end JabinWang
