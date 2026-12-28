import JabinWang.ShearSymbol
import JabinWang.TestGradient

/-!
# Transverse eigenfunctions indexed by the full integer lattice
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}
def frequency (n : Fin m → ℤ) (j : Fin m) := k * n j

def phase (n : Fin m → ℤ) : Cell m →L[ℝ] ℝ :=
  ∑ j, frequency n j • ContinuousLinearMap.proj j

theorem phase_apply (n : Fin m → ℤ) (x : Cell m) :
    phase n x = ∑ j, frequency n j * x j := by
  simp [phase,ContinuousLinearMap.sum_apply]

theorem phase_shift (n z : Fin m → ℤ) (x : Cell m) :
    phase n (x + fun j => (z j : ℝ)) =
      phase n x + (↑(∑ j, n j * z j) : ℝ) * (2 * π) := by
  rw [map_add,phase_apply n (fun j => (z j : ℝ)),Int.cast_sum,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul,frequency,k]
  ring

theorem phase_single (n : Fin m → ℤ) (j : Fin m) :
    phase n (Pi.single j 1) = frequency n j := by
  simp [phase_apply,Pi.single_apply]

def waveC (n : Fin m → ℤ) (y : Cell m) := Real.cos (phase n y)
def waveS (n : Fin m → ℤ) (y : Cell m) := Real.sin (phase n y)

theorem waveC_test (n : Fin m → ℤ) : PeriodicTest (waveC n) :=
  ⟨(phase n).contDiff.cos,fun z x => by
    rw [waveC,waveC,phase_shift,Real.cos_add_int_mul_two_pi]⟩

theorem waveS_test (n : Fin m → ℤ) : PeriodicTest (waveS n) :=
  ⟨(phase n).contDiff.sin,fun z x => by
    rw [waveS,waveS,phase_shift,Real.sin_add_int_mul_two_pi]⟩

theorem waveC_partial (n : Fin m → ℤ) (j : Fin m) :
    cellPartial j (waveC n) = -frequency n j • waveS n := by
  funext x
  rw [cellPartial,show fderiv ℝ (waveC n) x = _ from ((phase n).hasFDerivAt.cos).fderiv]
  simp [waveS,phase_single,mul_comm]

theorem waveS_partial (n : Fin m → ℤ) (j : Fin m) :
    cellPartial j (waveS n) = frequency n j • waveC n := by
  funext x
  rw [cellPartial,show fderiv ℝ (waveS n) x = _ from ((phase n).hasFDerivAt.sin).fderiv]
  simp [waveC,phase_single,mul_comm]

def eigenvalue (n : Fin m → ℤ) := ∑ j, frequency n j ^ 2

theorem waveC_lap (n : Fin m → ℤ) (y : Cell m) :
    lap (waveC n) y = -(eigenvalue n) * waveC n y := by
  rw [lap,eigenvalue,← Finset.sum_neg_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [waveC_partial,(waveS_test n).partial_smul,waveS_partial,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  ring

theorem waveS_lap (n : Fin m → ℤ) (y : Cell m) :
    lap (waveS n) y = -(eigenvalue n) * waveS n y := by
  rw [lap,eigenvalue,← Finset.sum_neg_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [waveS_partial,(waveC_test n).partial_smul,waveC_partial,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  ring

end

end Shear

end JabinWang
