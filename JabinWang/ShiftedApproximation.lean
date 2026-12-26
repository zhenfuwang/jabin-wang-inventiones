import JabinWang.WeakReferenceExtension
import JabinWang.WeakLiouville

/-!
# Smooth approximation at relative particle positions

The space-time law of one particle remains absolutely continuous under
spatial translation. Thus a single mollification sequence converges at
almost every relative position, jointly in the particle law and the
integration variable of the mean field.
-/

namespace JabinWang
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ContDiff Topology

variable {d N : ℕ} {E : Type*} {r : ℝ → Cell d → ℝ}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {T G M s : ℝ}

/-- Translating a particle by a second, independent position preserves
null sets of the ambient space-time measure under preimages. -/
theorem shiftedTimePosition_ac (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) (i : Fin N) :
    QuasiMeasurePreserving (fun z => (z.1.1, z.1.2 i - z.2))
      ((particleLaw (Measure.pi fun _ => torusVolume d) ρ s).prod (torusVolume d))
      (cellTimeVolume d) := by
  let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
  letI : SFinite μ := by unfold μ particleLaw; infer_instance
  have hpos : QuasiMeasurePreserving (timePosition i) μ (cellTimeVolume d) :=
    ⟨measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd), timePosition_ac ρ s i⟩
  refine QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun y => ?_)
  simpa only [Function.comp_def, timePosition, Prod.mk_sub_mk, sub_zero] using
    (measurePreserving_sub_right (cellTimeVolume d) (0, y)).quasiMeasurePreserving.comp hpos

/-- Smooth periodic approximations of the reference solution and one
spatial derivative, with a common uniform bound for both sequences. -/
theorem ReferenceSlab.shiftedApproximation (h : ReferenceSlab r P R T) (ht : 0 < T)
    (hg : ∀ s ∈ Icc 0 T, ∀ j x, |(P s).grad j x| ≤ G)
    (hH : ∀ᵐ s ∂volume.restrict (Icc 0 T), HessianL1 (P s) M)
    (hi : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 T)).prod volume))
    (htime : ReferenceTimeEquation r R.dt T) (hs : s ∈ Icc 0 T) (j : Fin d) (i : Fin N) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    ∃ φ : ℕ → ℝ × Cell d → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧ (∀ n, SpacePeriodic (φ n)) ∧
      (∃ C : ℝ, ∀ n z, ‖φ n z‖ ≤ C ∧ ‖spacePartial j (φ n) z‖ ≤ C) ∧
      ∀ᵐ z ∂μ.prod (torusVolume d),
        Tendsto (fun n => φ n (z.1.1, z.1.2 i - z.2)) atTop (𝓝 (r z.1.1 (z.1.2 i - z.2))) ∧
        Tendsto (fun n => spacePartial j (φ n) (z.1.1, z.1.2 i - z.2)) atTop
          (𝓝 ((P z.1.1).grad j (z.1.2 i - z.2))) := by
  intro μ
  obtain ⟨a, _, hd, heq, _, hm⟩ := h.extendWeak ht hg hH hi htime
  obtain ⟨C, hC⟩ := h.bounded
  let f := Function.uncurry (r ∘ reflectedTime T a)
  let g := fun z : ℝ × Cell d => (P (reflectedTime T a z.1)).grad j z.2
  have hf : LocallyIntegrable f (cellTimeVolume d) := hd.continuous.locallyIntegrable
  have hgrad : LocallyIntegrable g (cellTimeVolume d) := hd.grad_integrable j
  have hder (n : ℕ) : spacePartial j (smoothSeq (cellTimeVolume d) f n) =
      smoothSeq (cellTimeVolume d) g n := funext ((hd.grad j).smoothSeq hf n)
  refine ⟨smoothSeq (cellTimeVolume d) f, smoothSeq_smooth hf,
    fun n b => smoothSeq_periodic (hd.periodic b) n, ⟨max C G, ?_⟩, ?_⟩
  · intro n z
    have hf' : ∀ w, ‖f w‖ ≤ C := fun w => hC _ (hm w.1) w.2
    have hg' : ∀ w, ‖g w‖ ≤ G := fun w => by
      rw [Real.norm_eq_abs]
      exact hg _ (hm w.1) j w.2
    rw [hder]
    exact ⟨(smoothSeq_bound hf' n z).trans (le_max_left _ _),
      (smoothSeq_bound hg' n z).trans (le_max_right _ _)⟩
  · have ht' : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 s := particleLaw_time _ ρ s
    have hlim := (shiftedTimePosition_ac ρ s i).ae ((smoothSeq_ae hf).and (smoothSeq_ae hgrad))
    filter_upwards [hlim, Measure.quasiMeasurePreserving_fst.ae ht'] with z hz hz'
    have he : reflectedTime T a z.1.1 = z.1.1 := heq (Icc_subset_Icc_right hs.2 hz')
    simp only [f, g, Function.uncurry, Function.comp_apply, he] at hz
    simp only [hder]
    exact hz

end JabinWang
