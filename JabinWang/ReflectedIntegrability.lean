import JabinWang.ReferenceSlab

/-!
# Local integrability of the reflected time derivative

The derivative on the original time slab extends by zero. The two
additional nonconstant branches are restrictions of reflected copies
of this extension. The frozen tails have zero derivative, so no
integrability assumption is needed at the chosen interior slice.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ}

private theorem locallyIntegrable_time_flip {u : ℝ × Cell d → ℝ}
    (hu : LocallyIntegrable u (cellTimeVolume d)) (b : ℝ) :
    LocallyIntegrable (fun z : ℝ × Cell d => u (b - z.1, z.2)) (cellTimeVolume d) := by
  let e := (Homeomorph.subLeft b).prodCongr (Homeomorph.refl (Cell d))
  have he : MeasurePreserving e (cellTimeVolume d) (cellTimeVolume d) :=
    (volume.measurePreserving_sub_left b).prod (MeasurePreserving.id volume)
  apply (locallyIntegrable_map_homeomorph e).mp
  rwa [he.map_eq]

/-- Local integrability on the closed slab suffices for the signed
reflected derivative on the whole cover. -/
theorem locallyIntegrable_reflectedSign {g : ℝ → Cell d → ℝ} {t a : ℝ}
    (ha : a ∈ Ioo 0 t)
    (hg : LocallyIntegrable (Function.uncurry g) ((volume.restrict (Icc 0 t)).prod volume)) :
    LocallyIntegrable (fun z : ℝ × Cell d =>
      reflectedSign t a z.1 * g (reflectedTime t a z.1) z.2) (cellTimeVolume d) := by
  let S : Set (ℝ × Cell d) := Icc 0 t ×ˢ univ
  let u := S.indicator (Function.uncurry g)
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hu : LocallyIntegrable u (cellTimeVolume d) := by
    rw [Measure.restrict_prod_eq_prod_univ] at hg
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    unfold u IntegrableOn
    rw [integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict hS, inter_comm,
      ← Measure.restrict_restrict hK.measurableSet]
    exact hg.integrableOn_isCompact hK
  let L : Set (ℝ × Cell d) := Ico (-a) 0 ×ˢ univ
  let R : Set (ℝ × Cell d) := Ioc t (2 * t - a) ×ˢ univ
  have hL : MeasurableSet L := measurableSet_Ico.prod MeasurableSet.univ
  have hR : MeasurableSet R := measurableSet_Ioc.prod MeasurableSet.univ
  have h := (hu.sub ((locallyIntegrable_time_flip hu 0).indicator hL)).sub
    ((locallyIntegrable_time_flip hu (2 * t)).indicator hR)
  convert h using 1
  funext z
  have ht := ha.1.trans ha.2
  have he (s : ℝ) (hs : s ∈ Icc 0 t) : u (s, z.2) = g s z.2 :=
    indicator_of_mem (show (s, z.2) ∈ S from ⟨hs, trivial⟩) _
  simp only [Pi.sub_apply, zero_sub]
  rcases lt_or_ge z.1 0 with hneg | hpos
  · have hz : u z = 0 := indicator_of_notMem (show z ∉ S from fun h => hneg.not_ge h.1.1) _
    have hr : z ∉ R := fun h => (hneg.trans ht).not_ge h.1.1.le
    rw [hz, indicator_of_notMem hr]
    rcases lt_or_ge z.1 (-a) with hfar | hnear
    · have hl : z ∉ L := fun h => hfar.not_ge h.1.1
      simp [reflectedSign, hfar, indicator_of_notMem hl]
    · have hl : z ∈ L := ⟨⟨hnear, hneg⟩, trivial⟩
      have hle : -z.1 ≤ a := by linarith
      simp [reflectedSign, reflectedTime, hneg, not_lt.mpr hnear, min_eq_left hle,
        indicator_of_mem hl, he _ ⟨(neg_pos.mpr hneg).le, hle.trans ha.2.le⟩]
  · have hl : z ∉ L := fun h => h.1.2.not_ge hpos
    rw [indicator_of_notMem hl]
    rcases le_or_gt z.1 t with hin | hout
    · have hs : z.1 ∈ Icc 0 t := ⟨hpos, hin⟩
      have hr : z ∉ R := fun h => h.1.1.not_ge hin
      simp [indicator_of_notMem hr, reflectedSign_eq ha hs, reflectedTime_eq hs a, he _ hs]
    · have hz : u z = 0 := indicator_of_notMem (show z ∉ S from fun h => hout.not_ge h.1.2) _
      have hn : ¬z.1 < -a := not_lt.mpr ((neg_nonpos.mpr ha.1.le).trans hpos)
      rw [hz, reflectedSign, if_neg hn, if_neg (not_lt.mpr hpos), if_neg hout.not_ge]
      rcases le_or_gt z.1 (2 * t - a) with hnear | hfar
      · have hr : z ∈ R := ⟨⟨hout, hnear⟩, trivial⟩
        have hle : a ≤ 2 * t - z.1 := by linarith
        simp [reflectedTime, not_lt.mpr hpos, hout.not_ge, hnear, max_eq_left hle,
          indicator_of_mem hr, he _ ⟨ha.1.le.trans hle, by linarith⟩]
      · have hr : z ∉ R := fun h => hfar.not_ge h.1.2
        simp [indicator_of_notMem hr, hfar.not_ge]

end JabinWang
