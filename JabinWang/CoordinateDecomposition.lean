import JabinWang.CoordinateAverage
import JabinWang.PeriodicPrimitive

/-!
# A potential from one family of L¹ sections

Subtract the coordinate average first. This gives a derivative with
a bounded primitive in that coordinate. The remaining average is bounded
and is handled by the periodic primitive for bounded data.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {f : Cell d → ℝ} {j : Fin d} {B : ℝ}

namespace CoordinateL1

theorem parts (h : CoordinateL1 f j B) {φ : Cell d → ℝ} (hφ : PeriodicTest φ) :
    (∫ x, f x * φ x ∂torusVolume d) - (∫ x, coordinateMean f j x * φ x ∂torusVolume d) =
      -(∫ x, coordinatePrimitive f j x * cellPartial j φ x ∂torusVolume d) := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [← integral_sub (hφ.integrable_mul_right h.integrable)
      (hφ.integrable_mul_right h.mean_integrable)]
    simp_rw [← sub_mul]
    rw [torus_integral_coord (hφ.integrable_mul_right (f := fun x => f x - coordinateMean f j x) (h.integrable.sub h.mean_integrable)) j,
      torus_integral_coord ((hφ.partial j).integrable_mul_right h.primitive_integrable) j,
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    obtain ⟨hd, hg, _⟩ := hφ.coord_line j y
    have hi := h.lines (j.insertNth (α := fun _ => ℝ) 0 y)
    rw [coordinateSection_insert] at hi
    simpa only [coordinateMean, coordinatePrimitive, coordinateSection_insert, circleCentered,
      Fin.insertNth_apply_same] using circlePrimitive_parts hi hd hg

theorem integral_mean (h : CoordinateL1 f j B) :
    (∫ x, coordinateMean f j x ∂torusVolume d) = ∫ x, f x ∂torusVolume d := by
  have hp : PeriodicTest (fun _ : Cell d => (1 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  have he := h.parts hp
  simp [cellPartial] at he
  exact (sub_eq_zero.mp he).symm

theorem potential (h : CoordinateL1 f j B) :
    let m := ∫ x, f x ∂torusVolume d
    ∃ V : Fin d → Cell d → ℝ, (∀ i, Measurable (V i)) ∧
      (∀ i, ∀ b : Fin d → ℤ, Function.Periodic (V i) (fun l => (b l : ℝ))) ∧
      (∀ i x, |V i x| ≤ 2 * B + |m|) ∧
      ∀ φ, PeriodicTest φ → (∫ x, f x * φ x ∂torusVolume d) =
        m * (∫ x, φ x ∂torusVolume d) -
          ∑ i, ∫ x, V i x * cellPartial i φ x ∂torusVolume d := by
  intro m
  let r := fun x => coordinateMean f j x - m
  have hz : (∫ x, r x ∂torusVolume d) = 0 := by
    unfold r
    rw [integral_sub h.mean_integrable (integrable_const _), h.integral_mean,
      integral_const, measureReal_univ_eq_one, one_smul, sub_self]
  have hb (x : Cell d) : |r x| ≤ B + |m| :=
    (abs_sub _ _).trans (add_le_add (h.mean_bound x) le_rfl)
  obtain ⟨W, hw, hp, hc, he⟩ := exists_periodic_primitive (add_nonneg h.nonneg (abs_nonneg m))
    (h.mean_measurable.sub_const m)
    (fun b x => by rw [h.mean_periodic b]) hb hz
  let V := fun (i : Fin d) x => W i x + if i = j then coordinatePrimitive f j x else 0
  refine ⟨V, fun i => ?_, fun i b x => ?_, fun i x => ?_, fun φ hφ => ?_⟩
  · unfold V
    by_cases hi : i = j
    · simp only [if_pos hi]
      exact (hw _).add h.primitive_measurable
    · simp only [if_neg hi, add_zero]
      exact hw _
  · simp only [V, hp i b x, h.primitive_periodic b x]
  · have ha : |if i = j then coordinatePrimitive f j x else 0| ≤ B := by
      split
      · exact h.primitive_bound _
      · simpa using h.nonneg
    exact (abs_add_le _ _).trans ((add_le_add (hc _ _) ha).trans_eq (by ring))
  · have hW (i : Fin d) : Integrable (W i) (torusVolume d) :=
      Integrable.of_bound (hw i).aestronglyMeasurable _ (ae_of_all _ (hc i))
    have hstep (i : Fin d) :
        (∫ x, V i x * cellPartial i φ x ∂torusVolume d) =
          (∫ x, W i x * cellPartial i φ x ∂torusVolume d) +
          if i = j then (∫ x, coordinatePrimitive f j x * cellPartial j φ x ∂torusVolume d)
            else 0 := by
      by_cases hi : i = j
      · subst i
        simp only [V, if_true, add_mul]
        rw [integral_add ((hφ.partial j).integrable_mul_right (hW j))
          ((hφ.partial j).integrable_mul_right h.primitive_integrable)]
      · simp [V, hi]
    have hh := he φ hφ
    simp only [sub_mul] at hh
    rw [integral_sub (hφ.integrable_mul_right h.mean_integrable)
      (hφ.integrable.const_mul m), integral_const_mul] at hh
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith only [h.parts hφ, hh]

theorem absolutePotential (h : CoordinateL1 f j B) : AbsolutePotential f := by
  obtain ⟨V, hm, _, hb, he⟩ := h.abs.potential
  exact ⟨_, V, fun i => memLp_top_of_bound (hm i).aestronglyMeasurable _
    (ae_of_all _ (hb i)), he⟩

end CoordinateL1
end JabinWang
