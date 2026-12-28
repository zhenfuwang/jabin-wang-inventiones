import JabinWang.ShearField
import JabinWang.TestGradient

/-!
# Transverse pullbacks and slices of smooth periodic tests
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m : ℕ} {u g : Cell m → ℝ} {φ : Cell (m+1) → ℝ}

def projection (m : ℕ) : Cell (m+1) →L[ℝ] Cell m :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ

theorem transverse_test (hu : PeriodicTest u) : PeriodicTest (u ∘ transverse) :=
  ⟨hu.1.comp (projection m).contDiff,fun z x => hu.2 (fun j => z j.succ) (transverse x)⟩

theorem transverse_variation (hu : PeriodicTest u) :
    testVariation (u ∘ transverse) = testVariation u := by
  have hd (j : Fin (m+1)) (x : Cell (m+1)) :
      cellPartial j (u ∘ transverse) x =
        fderiv ℝ u (transverse x) (transverse (Pi.single j 1)) :=
    DFunLike.congr_fun (((hu.1.differentiable (by simp) _).hasFDerivAt.comp x
      (projection m).hasFDerivAt).fderiv) _
  have hz : transverse (Pi.single 0 1 : Cell (m+1)) = 0 := by
    ext j
    simp [transverse]
  have hs (j : Fin m) : transverse (Pi.single j.succ 1 : Cell (m+1)) = Pi.single j 1 := by
    ext k
    simp [transverse,Pi.single_apply]
  rw [testVariation,Fin.sum_univ_succ]
  simp only [hd,hz,map_zero,norm_zero,integral_zero,zero_add,hs]
  exact Finset.sum_congr rfl fun j _ =>
    integral_preserving (transverse_preserving m) (hu.partial j).1.continuous.measurable.norm

def embed (m : ℕ) : Cell m →L[ℝ] Cell (m+1) :=
  ContinuousLinearMap.pi (Fin.cons (0 : Cell m →L[ℝ] ℝ)
    (fun j : Fin m => ContinuousLinearMap.proj j))

def atLevel (t : ℝ) (y : Cell m) : Cell (m+1) :=
  (0 : Fin (m+1)).insertNth (α := fun _ => ℝ) t y

theorem atLevel_eq (m : ℕ) (t : ℝ) :
    (atLevel t : Cell m → Cell (m+1)) = fun y => Pi.single 0 t + embed m y := by
  funext y
  ext i
  cases i using Fin.cases with
  | zero => simp [atLevel,embed]
  | succ j =>
    change transverse (atLevel t y) j = _
    simp [atLevel,transverse,embed]

theorem slice_test (hφ : PeriodicTest φ) (t : ℝ) :
    PeriodicTest (φ ∘ atLevel t) := by
  constructor
  · rw [atLevel_eq]
    exact hφ.1.comp (contDiff_const.add (embed m).contDiff)
  intro z y
  let w : Fin (m+1) → ℤ := Fin.cons 0 z
  have he : atLevel t (y + fun j => (z j : ℝ)) = atLevel t y + fun j => (w j : ℝ) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [atLevel,w]
    | succ j =>
      change transverse (atLevel t _) j = transverse (atLevel t y) j + _
      simp [atLevel,transverse,w]
  exact (congrArg φ he).trans (hφ.2 w _)

theorem slice_partial (hφ : PeriodicTest φ) (t : ℝ) (j : Fin m) :
    cellPartial j (φ ∘ atLevel t) = cellPartial j.succ φ ∘ atLevel t := by
  have he : embed m (Pi.single j 1) = Pi.single j.succ 1 := by
    ext i
    cases i using Fin.cases with
    | zero => simp [embed]
    | succ k => simp [embed,Pi.single_apply]
  funext y
  have hd : HasFDerivAt (atLevel t) (embed m) y := by
    rw [atLevel_eq]
    exact (embed m).hasFDerivAt.const_add _
  rw [cellPartial,((hφ.1.differentiable (by simp) _).hasFDerivAt.comp y hd).fderiv,
    ContinuousLinearMap.comp_apply,he]
  rfl

end

end Shear

end JabinWang
