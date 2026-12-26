import JabinWang.ClosedTraces

/-!
# Identification of the selected traces with the original particle laws

The cluster filter for the terminal law can be refined to ignore any
null set of times in the original density. Thus every selected slice
comes from good times of the supplied flow, including the last slice.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {v : ℝ → Cell d → ℝ}
  {p : (Fin N → Cell d) → ℝ} {B : ℝ → ℝ} {t s : ℝ}

/-- One filter of good times realizes all bounded measurable pairings. -/
def EssentialCluster (ρ : ℝ → (Fin N → Cell d) → ℝ) (p : (Fin N → Cell d) → ℝ)
    (t s : ℝ) : Prop :=
  ∃ l : Filter ℝ, l.NeBot ∧ l ≤ traceFilter t s ∧
    ∀ φ : (Fin N → Cell d) → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      Tendsto (fun u => ∫ x, ρ u x * φ x ∂Measure.pi (fun _ => torusVolume d)) l
        (𝓝 (∫ x, p x * φ x ∂Measure.pi (fun _ => torusVolume d)))

private theorem tendsto_bind_nhds {f g : ℝ → ℝ} {l : Filter ℝ} {m : ℝ → Filter ℝ} {a : ℝ}
    (hg : Tendsto g l (𝓝 a)) (hf : ∀ᶠ u in l, Tendsto f (m u) (𝓝 (g u))) :
    Tendsto f (l.bind m) (𝓝 a) := by
  intro S hS
  obtain ⟨V, hsub, ho, ha⟩ := mem_nhds_iff.mp hS
  change ∀ᶠ u in l, ∀ᶠ y in m u, f y ∈ S
  filter_upwards [hg.eventually (ho.eventually_mem ha), hf] with u hu hfu
  exact (hfu.eventually (ho.eventually_mem hu)).mono fun _ hy => hsub hy

/-- First take the essential limit at an interior time and then let
those times approach t. This gives a single filter of original times. -/
theorem TerminalCluster.essential (h : TerminalCluster q p t) (hq : InteriorJoint ρ q t) :
    EssentialCluster ρ p t t := by
  obtain ⟨U, hU, hh⟩ := h
  let m := fun s => traceFilter ((s + t) / 2) s
  let l := (U : Filter ℝ).bind m
  have hs : ∀ᶠ s in (U : Filter ℝ), s ∈ Ico 0 t := hU self_mem_nhdsWithin
  have hmid (s) (hs : s ∈ Ico 0 t) :
      (s + t) / 2 ∈ Ioo 0 t ∧ s ∈ Icc 0 ((s + t) / 2) :=
    ⟨⟨hs.1.trans_lt (left_lt_add_div_two.mpr hs.2), add_div_two_lt_right.mpr hs.2⟩,
      hs.1, (left_lt_add_div_two.mpr hs.2).le⟩
  haveI : l.NeBot := by
    refine ⟨fun he => ?_⟩
    have hf : ∀ᶠ x in l, False := by simp [he]
    obtain ⟨u, hu, hfalse⟩ := (hs.and (eventually_bind.mp hf)).exists
    haveI : (m u).NeBot := traceFilter_neBot (hmid u hu).1.1 (hmid u hu).2
    exact hfalse.exists.choose_spec
  have hlt : l ≤ 𝓝 t := by
    have hid : Tendsto id (U : Filter ℝ) (𝓝 t) := hU.trans nhdsWithin_le_nhds
    exact tendsto_id'.mp (tendsto_bind_nhds (f := id) (m := m) hid
      (Eventually.of_forall fun _ => tendsto_id'.mpr inf_le_left))
  have hle : l ≤ ae (volume.restrict (Icc 0 t)) := by
    refine bind_le (hs.mono fun u hu => ?_)
    exact inf_le_of_right_le
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (hmid u hu).1.2.le) le_rfl))
  refine ⟨l, inferInstance, le_inf hlt hle, ?_⟩
  intro φ hφ hb
  refine tendsto_bind_nhds (hh φ hφ hb) (hs.mono fun u hu => ?_)
  exact (hq.localLimit _ (hmid u hu).1).limit u (hmid u hu).2 φ hφ hb

theorem ClosedTraces.essential (h : ClosedTraces ρ q v t B) (hs : s ∈ Icc 0 t) :
    EssentialCluster ρ (q s) t s := by
  rcases hs.2.eq_or_lt with hst | hst
  · subst s
    exact h.terminal.essential h.toInteriorJoint
  obtain ⟨u, hsu, hut⟩ := exists_between hst
  have hu := hs.1.trans_lt hsu
  have hsu' : s ∈ Icc 0 u := ⟨hs.1, hsu.le⟩
  exact ⟨traceFilter u s, traceFilter_neBot hu hsu',
    inf_le_inf_left _ (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hut.le) le_rfl)),
    (h.localLimit u ⟨hu, hut⟩).limit s hsu'⟩

/-- If an actual trace is given, every selection agrees with it.
Only continuity of the smooth joint test pairings at this time is used. -/
theorem ClosedTraces.eq_of_limit (h : ClosedTraces ρ q v t B) (hs : s ∈ Icc 0 t)
    (hpm : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hc : JointConvergence ρ p (traceFilter t s)) :
    q s =ᵐ[Measure.pi (fun _ => torusVolume d)] p := by
  obtain ⟨l, hl, hle, hlim⟩ := h.essential hs
  refine eq_of_joint_tests ⟨h.measurable.of_uncurry_left, h.nonneg s, h.mass s hs⟩
    ⟨hpm, hp, hm⟩ ?_
  intro φ hφ
  exact tendsto_nhds_unique (hlim φ hφ.1.continuous.measurable hφ.2.2) ((hc φ hφ).mono_left hle)

end JabinWang
