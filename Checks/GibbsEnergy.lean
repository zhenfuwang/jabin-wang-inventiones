import Checks.GibbsKernel
import JabinWang.CompactParticle

/-!
# Differentiating the mean-field Gibbs exponent

The derivative of the double sum has two equal contributions, one
from each occurrence of a particle. The diagonal terms are constant.
The result is exactly the row mean used in equation (6).
-/

namespace JabinWang.Checks
open Finset

variable {N d : ℕ} {W : Cell d → ℝ}

/-- The diagonal adds the constant W(0) for N positive. It cancels in
the normalization of the density. -/
noncomputable def gibbsEnergy (W : Cell d → ℝ) (x : Fin N → Cell d) : ℝ :=
  (∑ l, ∑ k, W (x l - x k)) / N

private theorem sum_test {f : Fin N → (Fin N → Cell d) → ℝ}
    (h : ∀ l, JointPeriodicTest (f l)) : JointPeriodicTest (fun x => ∑ l, f l x) :=
  joint_of_periodic (ContDiff.sum (f := f) fun l _ => (h l).1)
    (fun a x => sum_congr rfl fun l _ => (h l).2.1 a x)

private theorem sum_partial {f : Fin N → (Fin N → Cell d) → ℝ}
    (h : ∀ l, JointPeriodicTest (f l)) (i : Fin N) (j : Fin d) (x : Fin N → Cell d) :
    jointPartial i j (fun y => ∑ l, f l y) x = ∑ l, jointPartial i j (f l) x := by
  have hd (l : Fin N) (_ : l ∈ univ) := (h l).1.differentiable (by simp) x
  rw [jointPartial, fderiv_fun_sum hd, ContinuousLinearMap.sum_apply]
  rfl

namespace PairPotential

theorem pair_test (h : PairPotential W) (l k : Fin N) :
    JointPeriodicTest (fun x : Fin N → Cell d => W (x l - x k)) := by
  refine joint_of_periodic (h.test.1.comp
    ((contDiff_apply ℝ (Cell d) l).sub (contDiff_apply ℝ (Cell d) k))) ?_
  intro a x
  have he : (x + fun i j => (a i j : ℝ)) l - (x + fun i j => (a i j : ℝ)) k =
      (x l - x k) + fun j => ((a l j - a k j : ℤ) : ℝ) := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    ring
  dsimp only
  rw [he, h.test.2 (fun j => a l j - a k j)]

theorem pair_partial (h : PairPotential W) (l k i : Fin N) (j : Fin d)
    (x : Fin N → Cell d) :
    jointPartial i j (fun y : Fin N → Cell d => W (y l - y k)) x =
      (if l = i then cellPartial j W (x i - x k) else 0) +
      (if k = i then cellPartial j W (x i - x l) else 0) := by
  have hd := (h.test.1.differentiable (by simp) (x l - x k)).hasFDerivAt.comp x
    ((hasFDerivAt_apply (𝕜 := ℝ) l x).sub (hasFDerivAt_apply (𝕜 := ℝ) k x))
  rw [jointPartial, show fderiv ℝ (fun y : Fin N → Cell d => W (y l - y k)) x = _ from hd.fderiv]
  have ho : -cellPartial j W (x l - x k) = cellPartial j W (x k - x l) := by
    simpa only [neg_sub] using (h.odd j (x l - x k)).symm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, map_sub]
  rw [sub_eq_add_neg]
  congr 1
  · split_ifs with hl
    · subst l
      rfl
    · exact map_zero _
  · split_ifs with hk
    · subst k
      exact ho
    · rw [map_zero, neg_zero]

theorem energy_test (h : PairPotential W) (N : ℕ) :
    JointPeriodicTest (gibbsEnergy (N := N) W) := by
  have ht := sum_test (fun l : Fin N => sum_test (h.pair_test l))
  refine joint_of_periodic (ht.1.div_const _) fun a x => ?_
  exact congrArg (fun r => r / (N : ℝ)) (ht.2.1 a x)

theorem energy_partial (h : PairPotential W) (i : Fin N) (j : Fin d) (x : Fin N → Cell d) :
    jointPartial i j (gibbsEnergy W) x = particleRow (gibbsKernel W j) i (0, x) := by
  have ht (l : Fin N) := sum_test (h.pair_test l)
  unfold gibbsEnergy
  simp only [div_eq_mul_inv, jointPartial_mul_const (sum_test ht),
    sum_partial ht, fun l => sum_partial (h.pair_test l), h.pair_partial,
    sum_add_distrib, particleRow, empiricalRowMean, gibbsKernel]
  rw [sum_comm (f := fun l k => if l = i then cellPartial j W (x i - x k) else 0)]
  simp [two_mul, sum_add_distrib]

end PairPotential
end JabinWang.Checks
