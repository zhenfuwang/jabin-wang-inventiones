import JabinWang.PeriodicParts

/-!
# Comparison under averaging a periodic test with a translate
-/

namespace JabinWang
open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p q g f : Cell d → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {j : Fin d} {t s L : ℝ}

theorem PeriodicTest.half_sum_le (hp : PeriodicTest p)
    (hq : Integrable q (torusVolume d)) (a : Cell d)
    (h : ∀ x, 2 * |q x| ≤ |p x| + |p (x+a)|) :
    (∫ x, |q x| ∂torusVolume d) ≤ ∫ x, |p x| ∂torusVolume d := by
  have hm := integral_cell_shift (f := fun x => |p x|)
    (fun b x => congrArg abs (hp.2 b x)) a
  have hi := integral_mono (hq.abs.const_mul (2:ℝ))
    (hp.integrable.abs.add (hp.shift a).integrable.abs) h
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hp.integrable.abs (hp.shift a).integrable.abs, hm] at hi
  linarith

theorem periodic_linear_combination (hp : PeriodicTest p) (hq : PeriodicTest q) (a b : ℝ) :
    PeriodicTest (fun x => a * p x - b * q x) := by
  refine ⟨(contDiff_const.mul hp.1).sub (contDiff_const.mul hq.1), fun m x => ?_⟩
  simp only [hp.2 m x, hq.2 m x]

end JabinWang
