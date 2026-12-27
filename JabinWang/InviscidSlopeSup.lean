import JabinWang.TorusSlope

/-!
# A measurable one-sided slope on the torus

A countable dense set gives a jointly measurable supremum. On each
continuous periodic slice it controls every comparison point, including
integer translates of the anchor. Any slope witness for (45) dominates
the supremum on its good set.
-/

namespace JabinWang.Inviscid
open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {d : ℕ} {s : Fin d → Cell d → ℝ} {x : Cell d} {B : ℝ}

noncomputable def upperSlope (s : Fin d → Cell d → ℝ) (x : Cell d) : ℝ≥0∞ :=
  ⨆ j, ⨆ n : ℕ, ENNReal.ofReal
    (|s j x - s j (denseSeq (Cell d) n)| / ‖torusPoint (x - denseSeq (Cell d) n)‖)

theorem upperSlope_measurable {X : Type*} [MeasurableSpace X]
    {g : X → Fin d → Cell d → ℝ} (hg : ∀ j, Measurable (fun z : X × Cell d => g z.1 j z.2)) :
    Measurable (fun z : X × Cell d => upperSlope (g z.1) z.2) := by
  unfold upperSlope
  refine Measurable.iSup fun j => Measurable.iSup fun n => ?_
  let y := denseSeq (Cell d) n
  have hy := (hg j).comp (show Measurable (fun z : X × Cell d => (z.1,y)) by fun_prop)
  exact ((continuous_abs.measurable.comp ((hg j).sub hy)).div (continuous_torusPoint.measurable.comp
    (measurable_snd.sub measurable_const)).norm).ennreal_ofReal

theorem torusPoint_int_add (b : Fin d → ℤ) (x : Cell d) :
    torusPoint (x + fun j => (b j : ℝ)) = torusPoint x := by
  ext j
  have hz : ((b j : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨b j, by simp⟩
  simp only [torusPoint, Pi.add_apply, AddCircle.coe_add, hz, add_zero]

theorem upperSlope_periodic (hs : ∀ j, ∀ b : Fin d → ℤ,
    Function.Periodic (s j) (fun k => (b k : ℝ))) (b : Fin d → ℤ) :
    Function.Periodic (upperSlope s) (fun k => (b k : ℝ)) := by
  intro x
  simp only [upperSlope, fun j => hs j b x, add_sub_right_comm x, torusPoint_int_add]

theorem upperSlope_le (hB : 0 ≤ B)
    (h : ∀ y j, |s j x - s j y| ≤ B * ‖torusPoint (x - y)‖) :
    upperSlope s x ≤ ENNReal.ofReal B := by
  refine iSup_le fun j => iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
  let y := denseSeq (Cell d) n
  rcases (norm_nonneg (torusPoint (x-y))).eq_or_lt with he|he
  · rw [← he, div_zero]
    exact hB
  exact (div_le_iff₀ he).mpr (h y j)

theorem upperSlope_bound (hp : ∀ j, ∀ b : Fin d → ℤ,
    Function.Periodic (s j) (fun k => (b k : ℝ))) (hc : ∀ j, Continuous (s j))
    (hx : upperSlope s x ≠ ∞) (y : Cell d) (j : Fin d) :
    |s j x - s j y| ≤ (upperSlope s x).toReal * ‖torusPoint (x - y)‖ := by
  refine (denseRange_denseSeq (Cell d)).induction_on (p := fun z =>
    |s j x - s j z| ≤ (upperSlope s x).toReal * ‖torusPoint (x - z)‖) y ?_ ?_
  · exact isClosed_le (continuous_const.sub (hc j)).abs
      (continuous_const.mul (continuous_torusPoint.comp (continuous_const.sub continuous_id)).norm)
  intro n
  let z := denseSeq (Cell d) n
  rcases (norm_nonneg (torusPoint (x-z))).eq_or_lt with he|he
  · obtain ⟨b,hb⟩ := torus_nearest x z
    have heq := dist_le_zero.mp (hb.trans_eq he.symm)
    have hv : s j x = s j z := (congrArg (s j) heq).trans (hp j b z)
    rw [hv, sub_self, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  refine (div_le_iff₀ he).mp ?_
  have hl : ENNReal.ofReal (|s j x - s j z| / ‖torusPoint (x-z)‖) ≤ upperSlope s x :=
    le_iSup_of_le j (le_iSup_of_le n le_rfl)
  exact (ENNReal.ofReal_le_iff_le_toReal hx).mp hl

end JabinWang.Inviscid
