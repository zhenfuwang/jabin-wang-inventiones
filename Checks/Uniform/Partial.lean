import JabinWang.LawRelative
import JabinWang.PeriodicCalculus

/-!
# Derivative cancellation under the uniform particle law

Fix all particles except one and integrate over the remaining cell.
The integral of the derivative of a smooth periodic test vanishes there.
Fubini then gives the same cancellation for every joint coordinate
derivative and for the full joint Laplacian.
-/

namespace JabinWang.Checks
open MeasureTheory
open scoped ContDiff

variable {N d : ℕ} {φ : (Fin N → Cell d) → ℝ}

private theorem update_affine (x : Fin N → Cell d) (i : Fin N) :
    (fun y : Cell d => Function.update x i y) =
      fun y => Function.update x i 0 + ContinuousLinearMap.single ℝ (fun _ => Cell d) i y := by
  funext y a
  by_cases ha : a = i
  · subst a
    simp
  · simp [ha]

/-- A periodic configuration test restricts to a periodic test in any one position. -/
theorem joint_update (hφ : JointPeriodicTest φ) (x : Fin N → Cell d) (i : Fin N) :
    PeriodicTest (fun y => φ (Function.update x i y)) := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin N => Cell d) i
  have hd : ContDiff ℝ ∞ (fun y : Cell d => Function.update x i y) := by
    rw [update_affine]
    exact contDiff_const.add L.contDiff
  refine ⟨hφ.1.comp hd, fun a y => ?_⟩
  have he : Function.update x i (y + fun j => (a j : ℝ)) =
      Function.update x i y + fun k j => (((Pi.single i a : Fin N → Fin d → ℤ) k j : ℤ) : ℝ) := by
    funext k j
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk]
  dsimp only
  rw [he, hφ.2.1 (Pi.single i a)]

/-- The derivative of the restriction is the corresponding joint derivative. -/
theorem joint_update_partial (hφ : JointPeriodicTest φ) (x : Fin N → Cell d)
    (i : Fin N) (j : Fin d) (y : Cell d) :
    cellPartial j (fun w => φ (Function.update x i w)) y =
      jointPartial i j φ (Function.update x i y) := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin N => Cell d) i
  have hL : HasFDerivAt (fun w : Cell d => Function.update x i w) L y := by
    rw [update_affine]
    exact L.hasFDerivAt.const_add _
  have hf := ((hφ.1.differentiable (by simp) (Function.update x i y)).hasFDerivAt.comp y hL).fderiv
  unfold cellPartial jointPartial
  rw [show fderiv ℝ (fun w => φ (Function.update x i w)) y = _ from hf]
  simp [L]

/-- To prove cancellation under the product measure it suffices to
prove it in one particle coordinate with the others fixed. -/
theorem integral_zero_of_update {g : (Fin N → Cell d) → ℝ} (i : Fin N)
    (hi : Integrable g (Measure.pi fun _ => torusVolume d))
    (h : ∀ x : Fin N → Cell d, (∫ y, g (Function.update x i y) ∂torusVolume d) = 0) :
    (∫ x, g x ∂Measure.pi fun _ => torusVolume d) = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => torusVolume d) i).symm
    have hi' := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
    rw [← he.integral_comp']
    refine (integral_prod_symm _ hi').trans ?_
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    simpa only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.update_insertNth] using
      h (i.insertNth (0 : Cell d) x)

theorem joint_integrable (hφ : JointPeriodicTest φ) :
    Integrable φ (Measure.pi fun _ => torusVolume d) := by
  obtain ⟨C, hC⟩ := hφ.2.2
  exact Integrable.of_bound hφ.1.continuous.aestronglyMeasurable C (ae_of_all _ hC)

theorem integral_jointPartial (hφ : JointPeriodicTest φ) (i : Fin N) (j : Fin d) :
    (∫ x, jointPartial i j φ x ∂Measure.pi fun _ => torusVolume d) = 0 := by
  refine integral_zero_of_update i (joint_integrable (partial_joint hφ i j)) (fun x => ?_)
  simpa only [joint_update_partial hφ x i j] using (joint_update hφ x i).integral_partial j

theorem integral_jointLaplacian (hφ : JointPeriodicTest φ) :
    (∫ x, jointLaplacian φ x ∂Measure.pi fun _ => torusVolume d) = 0 := by
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) :=
    joint_integrable (partial_joint (partial_joint hφ i j) i j)
  change (∫ x, ∑ i, ∑ j, jointPartial i j (jointPartial i j φ) x
    ∂Measure.pi fun _ => torusVolume d) = 0
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (hi i))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finset_sum _ (hi i)]
  exact Finset.sum_eq_zero fun j _ => integral_jointPartial (partial_joint hφ i j) i j

end JabinWang.Checks
