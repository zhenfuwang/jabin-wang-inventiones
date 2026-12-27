import JabinWang.ConfigurationCalculus
import JabinWang.CellShift

/-!
# Translation of periodic tests on the full configuration space
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

theorem JointPeriodicTest.integral_single (hf : JointPeriodicTest φ)
    (i : Fin N) (v : Cell d) :
    (∫ x, φ (x + Pi.single i v) ∂base N d) = ∫ x, φ x ∂base N d := by
  refine integral_eq_of_update (torusVolume d) i (hf.shift _).integral hf.integral ?_
  intro x
  have he (y) : Function.update x i y + Pi.single i v = Function.update x i (y + v) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    simp [hj]
  simp_rw [he]
  exact integral_cell_shift (joint_update hf x i).2 v

theorem JointPeriodicTest.integral_shift (hf : JointPeriodicTest φ) (z : Config N d) :
    (∫ x, φ (x + z) ∂base N d) = ∫ x, φ x ∂base N d := by
  let u := fun S : Finset (Fin N) => ∑ i ∈ S, (Pi.single i (z i) : Config N d)
  have h (S) : (∫ x, φ (x + u S) ∂base N d) = ∫ x, φ x ∂base N d := by
    induction S using Finset.induction_on with
    | empty => simp [u]
    | @insert i S hi ih =>
      have he : u (insert i S) = Pi.single i (z i) + u S := Finset.sum_insert hi
      simp only [he, ← add_assoc]
      exact ((hf.shift (u S)).integral_single i (z i)).trans ih
  have he : u Finset.univ = z := by
    funext i
    simp [u, Finset.sum_apply,Pi.single_apply]
  simpa only [he] using h Finset.univ

namespace PeriodicFlow

theorem translate_pairing (hp : JointPeriodicTest p) (hf : JointPeriodicTest φ)
    (z : Config N d) :
    (∫ x, p (x + z) * φ x ∂base N d) = ∫ x, p x * φ (x - z) ∂base N d := by
  have h := (hp.mul (hf.shift (-z))).integral_shift z
  simpa only [← sub_eq_add_neg,add_sub_cancel_right] using h

end PeriodicFlow

end JabinWang
