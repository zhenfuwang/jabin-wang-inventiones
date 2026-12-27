import JabinWang.CoordinatePrimitive

/-!
# Uniform L¹ estimates on coordinate circles

A singular component may be unbounded near the diagonal, yet have a
uniformly bounded integral on every line in a suitable coordinate.
The coordinate can be chosen separately for each component.
-/

namespace JabinWang
open MeasureTheory Set

variable {n d : ℕ} {f : Cell d → ℝ} {j : Fin d} {B : ℝ}

noncomputable def coordinateSection (f : Cell d → ℝ) (j : Fin d) (x : Cell d) (s : ℝ) :=
  f (Function.update x j s)

structure CoordinateL1 (f : Cell d → ℝ) (j : Fin d) (B : ℝ) : Prop where
  measurable : Measurable f
  periodic : ∀ b : Fin d → ℤ, Function.Periodic f (fun l => (b l : ℝ))
  lines : ∀ x, Integrable (coordinateSection f j x) (volume.restrict (Ico 0 1))
  bound : ∀ x, (∫ s in Ico (0 : ℝ) 1, ‖coordinateSection f j x s‖) ≤ B

theorem coordinateSection_measurable (hm : Measurable f) (j : Fin d) :
    Measurable (Function.uncurry (coordinateSection f j)) := by
  refine hm.comp (show Measurable (fun z : Cell d × ℝ => Function.update z.1 j z.2) from ?_)
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i = j
  · subst i
    simpa only [Function.update_self] using (measurable_snd (α := Cell d) (β := ℝ))
  · simpa only [Function.update_of_ne hi] using (measurable_pi_apply i).comp
      (measurable_fst (α := Cell d) (β := ℝ))

theorem coordinateSection_insert {f : Cell (n + 1) → ℝ} (j : Fin (n + 1)) (y : Cell n)
    (s : ℝ) : coordinateSection f j (j.insertNth (α := fun _ => ℝ) s y) =
      fun r => f (j.insertNth (α := fun _ => ℝ) r y) := by
  funext r
  rw [coordinateSection, Fin.update_insertNth]

namespace CoordinateL1

theorem nonneg (h : CoordinateL1 f j B) : 0 ≤ B :=
  (integral_nonneg fun _ => norm_nonneg _).trans (h.bound 0)

theorem abs (h : CoordinateL1 f j B) : CoordinateL1 (fun x => |f x|) j B :=
  ⟨continuous_abs.measurable.comp h.measurable, fun b x => congrArg _ (h.periodic b x), fun x => (h.lines x).abs,
    fun x => by simpa [coordinateSection] using h.bound x⟩

theorem periodic_section (h : CoordinateL1 f j B) (x : Cell d) (b : Fin d → ℤ) :
    coordinateSection f j (x + fun i => (b i : ℝ)) = coordinateSection f j x := by
  funext s
  have he : Function.update (x + fun i => (b i : ℝ)) j s =
      Function.update x j s + fun i => ((Function.update b j 0 i : ℤ) : ℝ) := by
    funext l
    by_cases hl : l = j
    · subst l
      simp
    · simp [Function.update_of_ne hl]
  rw [coordinateSection, he, h.periodic, coordinateSection]

theorem integrable (h : CoordinateL1 f j B) : Integrable f (torusVolume d) := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    let m := volume.restrict (Ico (0 : ℝ) 1)
    have he (d : ℕ) : torusVolume d = Measure.pi (fun _ : Fin d => m) :=
      Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Ico 0 1)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    have hp := (measurePreserving_piFinSuccAbove (fun _ => m) j).symm
    rw [he, ← hp.integrable_comp_emb e.symm.measurableEmbedding, ← he]
    have hm := (h.measurable.comp e.symm.measurable).stronglyMeasurable
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y => ?_, Integrable.of_bound
        hm.norm.integral_prod_left'.aestronglyMeasurable B (ae_of_all _ fun y => ?_)⟩
    · have hi := h.lines (j.insertNth (α := fun _ => ℝ) 0 y)
      rw [coordinateSection_insert] at hi
      exact hi
    · have hb := h.bound (j.insertNth (α := fun _ => ℝ) 0 y)
      simp only [coordinateSection_insert] at hb
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hb

end CoordinateL1
end JabinWang
