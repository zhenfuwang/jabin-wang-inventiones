import JabinWang.ShearDistance
import JabinWang.ShearLaplacian

/-!
# Exact derivatives and gradient control of the trigonometric square
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

def squareGrad (u : Cell m → ℝ) (y : Cell m) := ∑ j, cellPartial j u y ^ 2

theorem square_partial (i : Fin m) :
    cellPartial i square = fun y => -k * sine i y := by
  funext y
  have hd (j : Fin m) (_ : j ∈ Finset.univ) :
      DifferentiableAt ℝ (fun x => 1 + cosine j x) y :=
    ((cosine_test j).1.differentiable (by simp) y).const_add _
  unfold cellPartial square
  rw [fderiv_fun_sum hd,ContinuousLinearMap.sum_apply]
  simp only [fderiv_const_add]
  change ∑ j, cellPartial i (cosine j) y = _
  simp only [cosine_partial,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]

theorem square_second (i : Fin m) (y : Cell m) :
    cellPartial i (cellPartial i square) y = -k ^ 2 * cosine i y := by
  rw [square_partial,cellPartial,
    fderiv_const_mul ((sine_test i).1.differentiable (by simp) y),
    ContinuousLinearMap.smul_apply,smul_eq_mul,← cellPartial,sine_partial,if_pos rfl]
  ring

theorem square_lap (y : Cell m) : lap square y = k ^ 2 * (m - square y) := by
  simp only [lap,square_second,← Finset.mul_sum,square,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem square_grad (y : Cell m) : squareGrad square y ≤ 2 * k ^ 2 * square y := by
  change (∑ j, cellPartial j square y ^ 2) ≤ 2 * k ^ 2 * ∑ j, (1 + cosine j y)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [square_partial, mul_pow,neg_sq,mul_comm 2,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [unit j y,sq_nonneg (1 + cosine j y)]

def shifted (δ : ℝ) (y : Cell m) := δ + square y

theorem shifted_test (m : ℕ) (δ : ℝ) : PeriodicTest (shifted (m := m) δ) :=
  ⟨contDiff_const.add (square_test m).1,fun z y =>
    congrArg (δ + ·) ((square_test m).2 z y)⟩

theorem shifted_pos (hδ : 0 < δ) (y : Cell m) : 0 < shifted δ y :=
  add_pos_of_pos_of_nonneg hδ (square_nonneg _)

theorem shifted_partial (δ : ℝ) (i : Fin m) : cellPartial i (shifted δ) = cellPartial i square := by
  funext y
  unfold cellPartial shifted
  rw [fderiv_const_add]

theorem shifted_lap (δ : ℝ) (y : Cell m) : lap (shifted δ) y = k ^ 2 * (m - square y) := by
  rw [← square_lap]
  simp only [lap,shifted_partial]

theorem shifted_grad (δ : ℝ) (y : Cell m) :
    squareGrad (shifted δ) y ≤ 2 * k ^ 2 * square y := by
  simpa only [squareGrad,shifted_partial] using square_grad y

end

end Shear

end JabinWang
