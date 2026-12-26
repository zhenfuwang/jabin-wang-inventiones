import JabinWang.PeriodicColumn
import JabinWang.PeriodicCalculus
import JabinWang.SobolevBounds

/-!
# Translates of a matrix with zero double divergence

For a fixed particle position y, translate the test by y and use translation
invariance of the cell integral. The same weak cancellation holds for the
kernel evaluated at x minus y. The periodic Sobolev approximation then
allows the Hessian of the reference density as a test.
-/

namespace JabinWang
open MeasureTheory Finset

variable {d : ℕ} {W : Fin d → Fin d → Cell d → ℝ} {B : ℝ}

/-- Matrix entries as two-particle kernels with flattened coordinate indices. -/
noncomputable def translatedMatrix (W : Fin d → Fin d → Cell d → ℝ)
    (k : Fin (d * d)) (x y : Cell d) : ℝ :=
  let j := finProdFinEquiv.symm k
  W j.1 j.2 (x - y)

theorem translatedMatrix_measurable (hm : ∀ i j, Measurable (W i j)) (k : Fin (d * d)) :
    Measurable (Function.uncurry (translatedMatrix W k)) :=
  (hm _ _).comp (measurable_fst.sub measurable_snd)

theorem translatedMatrix_bound (hb : ∀ i j x, |W i j x| ≤ B) (k : Fin (d * d))
    (x y : Cell d) : |translatedMatrix W k x y| ≤ B :=
  hb _ _ _

/-- Moving a fixed translation from the matrix to the smooth test commutes
with both coordinate derivatives. -/
theorem translated_double_divergence
    (hm : ∀ i j, Measurable (W i j))
    (hp : ∀ i j, ∀ b : Fin d → ℤ, Function.Periodic (W i j) (fun l => (b l : ℝ)))
    (hb : ∀ i j x, |W i j x| ≤ B)
    (hw : ∀ φ, PeriodicTest φ →
      (∑ i, ∑ j, ∫ x, W i j x * cellPartial j (cellPartial i φ) x ∂torusVolume d) = 0) :
    DoubleDivergenceFree (torusVolume d) (translatedMatrix W) PeriodicTest cellHessian := by
  intro y φ hφ
  have hi (k : Fin (d * d)) (_ : k ∈ univ) :
      Integrable (fun x => translatedMatrix W k x y * cellHessian φ k x) (torusVolume d) := by
    let j := finProdFinEquiv.symm k
    refine ((hφ.partial j.1).partial j.2).integrable.bdd_mul
      (translatedMatrix_measurable hm k).of_uncurry_right.aestronglyMeasurable ⟨B, fun x => ?_⟩
    rw [Real.norm_eq_abs]
    exact translatedMatrix_bound hb k x y
  rw [integral_finset_sum univ hi, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Eq.trans ?_ (hw _ (hφ.shift y))
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let F := fun x => W i j (x - y) * cellPartial j (cellPartial i φ) x
  have hp' (b : Fin d → ℤ) : Function.Periodic F (fun l => (b l : ℝ)) := by
    intro x
    unfold F
    rw [add_sub_right_comm, hp i j b, ((hφ.partial i).partial j).2 b]
  simpa only [translatedMatrix, cellHessian, Equiv.symm_apply_apply, cellPartial_shift,
    F, add_sub_cancel_right] using (integral_cell_shift hp' y).symm

end JabinWang
