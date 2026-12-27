import JabinWang.LawRelative
import JabinWang.PeriodicCalculus
import JabinWang.MarginalDensity

/-!
# Single-coordinate sections of joint tests and product densities

Hold all positions but one fixed. A joint test restricts to a periodic
test, and only one factor in the tensor density changes.
-/

namespace JabinWang
open MeasureTheory Finset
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

noncomputable def otherFactors (a : Cell d → ℝ) (x : Fin N → Cell d) (i : Fin N) :=
  ∏ k ∈ Finset.univ.erase i, a (x k)

theorem product_at (a : Cell d → ℝ) (x : Fin N → Cell d) (i : Fin N) :
    a (x i) * otherFactors a x i = productDensity N a x :=
  mul_prod_erase _ (fun k => a (x k)) (Finset.mem_univ i)

theorem product_update (a : Cell d → ℝ) (x : Fin N → Cell d) (i : Fin N) :
    (fun y => productDensity N a (Function.update x i y)) =
      fun y => a y * otherFactors a x i := by
  funext y
  rw [← product_at a (Function.update x i y) i, Function.update_self]
  refine congrArg (a y * ·) (prod_congr rfl fun k hk => ?_)
  rw [Function.update_of_ne (mem_erase.mp hk).1]

theorem integral_eq_of_update {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f g : (Fin N → X) → ℝ} (i : Fin N)
    (hf : Integrable f (Measure.pi fun _ => μ)) (hg : Integrable g (Measure.pi fun _ => μ))
    (h : ∀ x, (∫ y, f (Function.update x i y) ∂μ) = ∫ y, g (Function.update x i y) ∂μ) :
    (∫ x, f x ∂Measure.pi fun _ => μ) = ∫ x, g x ∂Measure.pi fun _ => μ :=
  le_antisymm (integral_le_of_update μ i hf hg (fun x => (h x).le))
    (integral_le_of_update μ i hg hf (fun x => (h x).ge))

end JabinWang
