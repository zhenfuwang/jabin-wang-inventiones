import JabinWang.SkewApproximation
import JabinWang.RegularizedKernel
import JabinWang.LocalMollification
import JabinWang.ActionConvergence

/-!
# Entrywise regularization of a skew matrix
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

variable {U : Ultrafilter ℕ} {q : ℕ → Population N d T} {B : ℕ → Potential d}

namespace Potential

open ContinuousLinearMap

variable (A : Potential d)

theorem smooth_entry (j k : Fin d) (n : ℕ) :
    PeriodicTest (smoothSeq volume (A.coeff j k) n) :=
  smoothSeq_potential (A.measurable j k) (A.periodic j k) (A.bound j k) n

/-- Use exactly the same convolution kernel in both transposed entries.
This preserves the bound with constant one, including in dimension one. -/
def mollified (n : ℕ) : Potential d where
  coeff j k := smoothSeq volume (A.coeff j k) n
  measurable j k := (A.smooth_entry j k n).1.continuous.measurable
  periodic j k := (A.smooth_entry j k n).2
  skew j k x := by
    rw [smoothSeq, smoothSeq, mollify, mollify, convolution_def, convolution_def,
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [lsmul_apply, smul_eq_mul]
    rw [A.skew j k, mul_neg]
  size := A.size
  nonneg := A.nonneg
  bound j k x := smoothSeq_bound (A.bound j k) n x

theorem mollified_approximation : A.Approximation A.mollified := by
  refine ⟨⟨A.size, fun _ => le_rfl⟩,fun j k => ?_⟩
  have hl : LocallyIntegrable (A.coeff j k) volume :=
    (locallyIntegrable_const A.size).mono (A.measurable j k).aestronglyMeasurable
      (ae_of_all _ fun x => (A.bound j k x).trans (Real.le_norm_self _))
  exact (smoothSeq_torus_L1 hl).integral_norm_sub

end Potential

end Skew

end

end JabinWang
