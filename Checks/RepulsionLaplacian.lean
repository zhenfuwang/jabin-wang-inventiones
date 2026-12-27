import Checks.RepulsionForce

/-!
# The exact configuration Laplacian including the diagonal correction
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

theorem pair_sine (j : Fin d) (i l : Fin N) :
    JointPeriodicTest (fun x : Fin N → Cell d => sine j (x i - x l)) := by
  refine joint_of_periodic ((sine_test j).1.comp
    ((contDiff_apply ℝ (Cell d) i).sub (contDiff_apply ℝ (Cell d) l))) ?_
  intro a x
  have he : (x + fun i k => (a i k : ℝ)) i - (x + fun i k => (a i k : ℝ)) l =
      (x i - x l) + fun k => ((a i k - a l k : ℤ) : ℝ) := by
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    ring
  dsimp only
  rw [he, (sine_test j).2 (fun k => a i k - a l k)]

theorem pair_partial (j : Fin d) (i l : Fin N) (x : Fin N → Cell d) :
    jointPartial i j (fun y => sine j (y i - y l)) x =
      (2*π) * (cosinePotential j (x i - x l) - if l = i then 1 else 0) := by
  by_cases h : l = i
  · subst l
    simp [jointPartial, sine, cosinePotential]
  have hd := ((((hasFDerivAt_apply (𝕜 := ℝ) j (x i - x l)).comp x
    ((hasFDerivAt_apply (𝕜 := ℝ) i x).sub (hasFDerivAt_apply (𝕜 := ℝ) l x))).mul_const
      (2*π)).sin)
  rw [jointPartial, show fderiv ℝ (fun y => sine j (y i - y l)) x = _ from hd.fderiv]
  simp [cosinePotential,h, mul_comm]

theorem row_test (j : Fin d) (i : Fin N) : JointPeriodicTest (row j i) :=
  joint_of_periodic (ContDiff.sum fun l _ => (pair_sine j i l).1)
    (fun a x => sum_congr rfl fun l _ => (pair_sine j i l).2.1 a x)

theorem row_partial (j : Fin d) (i : Fin N) (x : Fin N → Cell d) :
    jointPartial i j (row j i) x =
      (2*π) * ((∑ l, cosinePotential j (x i - x l)) - 1) := by
  have hd (l : Fin N) (_ : l ∈ Finset.univ) := (pair_sine j i l).1.differentiable (by simp) x
  have he : jointPartial i j (row j i) x =
      ∑ l, jointPartial i j (fun y => sine j (y i - y l)) x := by
    unfold row
    rw [jointPartial, fderiv_fun_sum hd, ContinuousLinearMap.sum_apply]
    rfl
  rw [he]
  simp [pair_partial, ← mul_sum, sum_sub_distrib]

theorem second_partial (j k : Fin d) (i : Fin N) (x : Fin N → Cell d) :
    jointPartial i k (jointPartial i k (potential j)) x =
      if j = k then rate * ((∑ l, cosinePotential j (x i - x l)) - 1) / N else 0 := by
  by_cases he : j = k
  · subst k
    have hh : jointPartial i j (potential j) =
        fun y => row j i y * (4*π/N) := by
      funext y
      rw [gradient_row, if_pos rfl]
      ring
    simp only [hh, jointPartial_mul_const (row_test j i), row_partial, if_true]
    unfold rate
    ring
  · have hh : jointPartial i k (potential j) = fun _ => 0 := by
      funext y
      rw [gradient_row, if_neg he]
    simp [hh, he, jointPartial]

theorem laplacian (hN : 0 < N) (j : Fin d) (x : Fin N → Cell d) :
    jointLaplacian (potential j) x = -rate * potential j x := by
  change (∑ i : Fin N, ∑ k : Fin d, jointPartial i k (jointPartial i k (potential j)) x) = _
  simp only [second_partial, sum_ite_eq, Finset.mem_univ, if_true, ← sum_div, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [potential, gibbsEnergy, repulsiveCosine, Pi.neg_apply, sum_neg_distrib]
  field_simp
  ring

end Checks.Repulsion

end JabinWang
