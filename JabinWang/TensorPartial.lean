import JabinWang.JointSections
import JabinWang.MarginalGradient
import JabinWang.TorusSobolev

/-!
# Weak differentiation of the reference tensor product

Replace one density factor by its weak derivative. This formula does
not involve division by the reference density and remains valid if
that density has zeros.
-/

namespace JabinWang
open MeasureTheory Finset Set

variable {N d : ℕ} {r g : Cell d → ℝ} {j : Fin d}

/-- The factor at i is g, and all other factors equal r. -/
noncomputable def tensorPartial (r g : Cell d → ℝ) (i : Fin N) (x : Fin N → Cell d) : ℝ :=
  g (x i) * otherFactors r x i

theorem integrable_tensorPartial (hr : Integrable r (torusVolume d))
    (hg : Integrable g (torusVolume d)) (i : Fin N) :
    Integrable (tensorPartial r g i) (Measure.pi fun _ => torusVolume d) := by
  let b := fun l : Fin N => if l = i then g else r
  have hi (l : Fin N) : Integrable (b l) (torusVolume d) := by
    by_cases h : l = i <;> simp [b, h, hr, hg]
  refine (Integrable.fintype_prod (f := b) hi).congr ?_
  filter_upwards with x
  rw [← mul_prod_erase _ (fun l => b l (x l)) (mem_univ i), tensorPartial, otherFactors]
  have he : b i = g := if_pos rfl
  rw [he]
  refine congrArg (g (x i) * ·) (prod_congr rfl fun l hl => ?_)
  rw [show b l = r from if_neg (mem_erase.mp hl).1]

theorem tensorPartial_update (r g : Cell d → ℝ) (x : Fin N → Cell d) (i : Fin N) (y : Cell d) :
    tensorPartial r g i (Function.update x i y) = g y * otherFactors r x i := by
  rw [tensorPartial, Function.update_self]
  refine congrArg (g y * ·) (prod_congr rfl fun l hl => ?_)
  rw [Function.update_of_ne (mem_erase.mp hl).1]

theorem TorusPartial.tensor (h : TorusPartial r g j)
    (hr : Integrable r (torusVolume d)) (hg : Integrable g (torusVolume d))
    (i : Fin N) {φ : (Fin N → Cell d) → ℝ} (hφ : JointPeriodicTest φ) :
    (∫ x, productDensity N r x * jointPartial i j φ x ∂Measure.pi fun _ => torusVolume d) =
      -(∫ x, tensorPartial r g i x * φ x ∂Measure.pi fun _ => torusVolume d) := by
  have hp : Integrable (productDensity N r) (Measure.pi fun _ => torusVolume d) :=
    Integrable.fintype_prod (f := fun _ => r) fun _ => hr
  have hi := (partial_joint hφ i j).observable.weighted hp
  have hj := hφ.observable.weighted (integrable_tensorPartial hr hg i)
  rw [← integral_neg]
  refine integral_eq_of_update _ i hi hj.neg (fun x => ?_)
  have hu (y : Cell d) : productDensity N r (Function.update x i y) = r y * otherFactors r x i :=
    congrFun (product_update r x i) y
  have he := h _ (joint_update hφ x i)
  simp only [joint_update_partial hφ] at he
  simp only [hu, tensorPartial_update, mul_right_comm _ (otherFactors r x i),
    integral_neg, integral_mul_const]
  rw [he, neg_mul, neg_neg]

end JabinWang
