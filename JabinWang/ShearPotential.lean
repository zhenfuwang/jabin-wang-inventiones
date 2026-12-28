import JabinWang.ShearSymbol
import JabinWang.TestGradient
import JabinWang.PeriodicProductRule
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Regularized inverse powers as periodic heat tests
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}
def barrier (δ s : ℝ) (y : Cell m) := shifted δ y ^ (-s)

theorem barrier_test (m : ℕ) (hδ : 0 < δ) (s : ℝ) :
    PeriodicTest (barrier (m := m) δ s) :=
  ⟨(shifted_test m δ).1.rpow contDiff_const (fun y => (shifted_pos hδ y).ne'),
    fun z y => congrArg (· ^ (-s)) ((shifted_test m δ).2 z y)⟩

theorem barrier_pos (hδ : 0 < δ) (s : ℝ) (y : Cell m) :
    0 < barrier δ s y := rpow_pos_of_pos (shifted_pos hδ y) _

theorem barrier_step (hδ : 0 < δ) (s : ℝ) (y : Cell m) :
    barrier δ (s + 1) y * shifted δ y = barrier δ s y := by
  unfold barrier
  rw [show -(s + 1) = -s - 1 by ring,rpow_sub_one (shifted_pos hδ y).ne',
    div_mul_cancel₀ _ (shifted_pos hδ y).ne']

theorem barrier_partial (hδ : 0 < δ) (s : ℝ) (i : Fin m) :
    cellPartial i (barrier δ s) =
      -s • (fun y => barrier δ (s + 1) y * cellPartial i (shifted δ) y) := by
  funext y
  have hd := ((shifted_test m δ).1.differentiable (by simp) y).hasFDerivAt.rpow_const
    (p := -s) (Or.inl (shifted_pos hδ y).ne')
  rw [cellPartial,show fderiv ℝ (barrier δ s) y = _ from hd.fderiv,
    ContinuousLinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    show -s - 1 = -(s + 1) by ring,mul_assoc]
  rfl

theorem barrier_second (hδ : 0 < δ) (s : ℝ) (i : Fin m) (y : Cell m) :
    cellPartial i (cellPartial i (barrier δ s)) y =
      s * (s + 1) * barrier δ (s + 2) y * cellPartial i (shifted δ) y ^ 2 -
      s * barrier δ (s + 1) y * cellPartial i (cellPartial i (shifted δ)) y := by
  have hu := barrier_test m hδ (s + 1)
  have hv := (shifted_test m δ).partial i
  rw [barrier_partial hδ,(hu.product hv).partial_smul,hu.product_partial hv,
    Pi.smul_apply,smul_eq_mul,barrier_partial hδ,Pi.smul_apply,smul_eq_mul,
    show s + 1 + 1 = s + 2 by ring]
  ring

theorem lap_barrier (hδ : 0 < δ) (s : ℝ) (y : Cell m) :
    lap (barrier δ s) y =
      s * (s + 1) * barrier δ (s + 2) y * squareGrad (shifted δ) y -
      s * barrier δ (s + 1) y * (k ^ 2 * (m - square y)) := by
  rw [← shifted_lap δ]
  simp only [lap,barrier_second hδ,Finset.sum_sub_distrib,← Finset.mul_sum,squareGrad]

end

end Shear

end JabinWang
