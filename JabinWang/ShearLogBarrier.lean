import JabinWang.ShearSource
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A logarithmic potential at the inverse-square threshold
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {c : Cell m}

def logBarrier (δ : ℝ) (y : Cell m) :=
  log (1 + 2 * (m : ℝ)) - log (shifted δ y)

theorem logBarrier_test (m : ℕ) (hδ : 0 < δ) : PeriodicTest (logBarrier (m := m) δ) :=
  ⟨contDiff_const.sub ((shifted_test m δ).1.log fun y => (shifted_pos hδ y).ne'),
    fun z y => congrArg (fun x => log (1 + 2 * (m : ℝ)) - log x) ((shifted_test m δ).2 z y)⟩

theorem logBarrier_nonneg (hδ : δ ∈ Ioc (0:ℝ) 1) (y : Cell m) :
    0 ≤ logBarrier δ y :=
  sub_nonneg.mpr (log_le_log (shifted_pos hδ.1 y) (add_le_add hδ.2 (square_le y)))

theorem logBarrier_partial (hδ : 0 < δ) (i : Fin m) :
    cellPartial i (logBarrier δ) =
      (-1:ℝ) • (fun y => barrier δ 1 y * cellPartial i (shifted δ) y) := by
  funext y
  have hd := (((shifted_test m δ).1.differentiable (by simp) y).hasFDerivAt.log
    (shifted_pos hδ y).ne').const_sub (log (1 + 2 * (m:ℝ)))
  rw [cellPartial, show fderiv ℝ (logBarrier δ) y = _ from hd.fderiv]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, barrier, rpow_neg_one, neg_one_mul, cellPartial]

theorem logBarrier_second (hδ : 0 < δ) (i : Fin m) (y : Cell m) :
    cellPartial i (cellPartial i (logBarrier δ)) y =
      barrier δ 2 y * cellPartial i (shifted δ) y ^ 2 -
      barrier δ 1 y * cellPartial i (cellPartial i (shifted δ)) y := by
  have hu := barrier_test m hδ 1
  have hv := (shifted_test m δ).partial i
  rw [logBarrier_partial hδ, (hu.product hv).partial_smul, hu.product_partial hv,
    Pi.smul_apply, smul_eq_mul, barrier_partial hδ, Pi.smul_apply, smul_eq_mul, one_add_one_eq_two]
  ring

theorem logBarrier_source (hδ : 0 < δ) (y : Cell m) :
    -lap (logBarrier δ) y = k ^ 2 * source δ 0 y := by
  have hh : lap (logBarrier δ) y = barrier δ 2 y * squareGrad (shifted δ) y -
      barrier δ 1 y * lap (shifted δ) y := by
    simp only [lap, logBarrier_second hδ, Finset.sum_sub_distrib, ← Finset.mul_sum, squareGrad]
  have hu : barrier δ 2 y * shifted δ y = barrier δ 1 y := by
    simpa using barrier_succ hδ 0 y
  rw [hh, grad_identity, shifted_lap]
  simp only [source, charge, zero_add, ← hu, shifted]
  ring

end

end Shear

end JabinWang
