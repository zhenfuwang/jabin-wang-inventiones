import JabinWang.InteriorTraces
import JabinWang.EntropyCompactness

/-!
# Selecting a terminal law

With compactly supported time tests the equation leaves the final slice
unspecified. Select a weak cluster law from the left, using times along
which the entropy approaches its lower limit. This keeps lower
semicontinuity and the same upper estimate on the entire closed slab.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {v : ℝ → Cell d → ℝ}
  {p : (Fin N → Cell d) → ℝ} {B : ℝ → ℝ} {t c s : ℝ}

/-- A common cluster law for all bounded measurable observables,
approaching from times strictly before t. -/
def TerminalCluster (q : ℝ → (Fin N → Cell d) → ℝ) (p : (Fin N → Cell d) → ℝ)
    (t : ℝ) : Prop :=
  ∃ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ 𝓝[Ico 0 t] t ∧
    ∀ φ : (Fin N → Cell d) → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      Tendsto (fun u => ∫ x, q u x * φ x ∂Measure.pi (fun _ => torusVolume d)) (U : Filter ℝ)
        (𝓝 (∫ x, p x * φ x ∂Measure.pi (fun _ => torusVolume d)))

namespace InteriorJoint

theorem measurable (h : InteriorJoint ρ q t) (ht : 0 < t) : Measurable (Function.uncurry q) := by
  obtain ⟨u, hu⟩ := nonempty_Ioo.mpr ht
  exact (h.localLimit u hu).measurable

theorem nonneg (h : InteriorJoint ρ q t) (ht : 0 < t) : ∀ s x, 0 ≤ q s x := by
  obtain ⟨u, hu⟩ := nonempty_Ioo.mpr ht
  exact (h.localLimit u hu).nonneg

theorem mass (h : InteriorJoint ρ q t) (hs : s ∈ Ico 0 t) :
    (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1 := by
  obtain ⟨u, hsu, hut⟩ := exists_between hs.2
  exact (h.localLimit u ⟨hs.1.trans_lt hsu, hut⟩).mass s ⟨hs.1, hsu.le⟩

theorem entropy_nonneg (h : InteriorJoint ρ q t) (hv : TraceReference v t c)
    (hb : ∀ s ∈ Ico 0 t, EntropyAt (q s) (v s) (B s)) (hs : s ∈ Ico 0 t) :
    0 ≤ particleEntropy (torusVolume d) (q s) (v s) :=
  particleEntropy_nonneg (h.nonneg (hs.1.trans_lt hs.2) s) (h.mass hs)
    (hv.pos (Ico_subset_Icc_self hs)) (hv.density s (Ico_subset_Icc_self hs)).2
    (hb s hs).integrable

/-- A terminal cluster density exists and its relative entropy is at most
the lower limit of the interior entropies. -/
theorem terminal (h : InteriorJoint ρ q t) (ht : 0 < t) (hN : 0 < N)
    (hv : TraceReference v t c) (hB : Continuous B)
    (hb : ∀ s ∈ Ico 0 t, EntropyAt (q s) (v s) (B s)) :
    ∃ p : (Fin N → Cell d) → ℝ, Measurable p ∧ (∀ x, 0 ≤ p x) ∧
      (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1 ∧ TerminalCluster q p t ∧
      EntropyAt p (v t) (B t) ∧ particleEntropy (torusVolume d) p (v t) ≤
        liminf (fun s => particleEntropy (torusVolume d) (q s) (v s)) (𝓝[Ico 0 t] t) := by
  let l := 𝓝[Ico 0 t] t
  let H := fun s => particleEntropy (torusVolume d) (q s) (v s)
  haveI : l.NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ico ht.ne]
    exact right_mem_Icc.mpr ht.le
  have hin : ∀ᶠ s in l, s ∈ Ico 0 t := self_mem_nhdsWithin
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn hB.continuousOn
  have hlow : l.IsBoundedUnder (· ≥ ·) H := ⟨0, hin.mono fun _ hs => h.entropy_nonneg hv hb hs⟩
  have hhigh : ∀ᶠ s in l, H s ≤ A := hin.mono fun s hs =>
    (hb s hs).bound.trans ((Real.le_norm_self _).trans (hA s (Ico_subset_Icc_self hs)))
  obtain ⟨U, hU, hlim⟩ := exists_ultrafilter_liminf hlow ⟨A, hhigh⟩
  obtain ⟨C, hC⟩ := hv.logBound
  have he : ∀ᶠ s in (U : Filter ℝ),
      Integrable (fun x => q s x * Real.log (q s x)) (Measure.pi fun _ => torusVolume d) ∧
      (∫ x, q s x * Real.log (q s x) ∂Measure.pi fun _ => torusVolume d) ≤ A * N + N * C := by
    filter_upwards [hin.filter_mono hU, hhigh.filter_mono hU] with s hs hle
    have ha : EntropyAt (q s) (v s) A := ⟨(hb s hs).integrable, hle⟩
    exact ha.total hN hv (Ico_subset_Icc_self hs) (h.nonneg ht s) (h.mass hs)
      (hC s (Ico_subset_Icc_self hs))
  obtain ⟨p, hpm, hp, hm, hq⟩ := density_limit_ultrafilter (h.nonneg ht)
    (fun _ => (h.measurable ht).of_uncurry_left) ((hin.mono fun _ hs => h.mass hs).filter_mono hU) he
  have hc : JointConvergence q p (U : Filter ℝ) :=
    fun φ hφ => hq φ hφ.1.continuous.measurable hφ.2.2
  have ht' := right_mem_Icc.mpr ht.le
  have hl := hU.trans (nhdsWithin_mono t Ico_subset_Icc_self)
  have hle := hv.limit hN ht' hl hpm hp hm hc hlim (by
    filter_upwards [hin.filter_mono hU] with s hs
    exact ⟨ae_of_all _ (h.nonneg ht s), h.mass hs, (hb s hs).integrable, le_rfl⟩)
  have hB' : Tendsto B (U : Filter ℝ) (𝓝 (B t)) :=
    hB.continuousAt.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)
  have hfin := le_of_tendsto_of_tendsto hlim hB'
    ((hin.mono fun s hs => (hb s hs).bound).filter_mono hU)
  exact ⟨p, hpm, hp, hm, ⟨U, hU, hq⟩, ⟨hle.integrable, hle.bound.trans hfin⟩, hle.bound⟩

end InteriorJoint

end JabinWang
