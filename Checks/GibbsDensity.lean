import Checks.GibbsEnergy
import Checks.StationaryEquation

/-!
# Reversible Gibbs probability densities

Normalization on the whole configuration space allows correlations
between the particles. The derivative of the normalizing constant
vanishes, so the score is exactly the empirical mean force.
-/

namespace JabinWang.Checks
open MeasureTheory

variable {N d : ℕ} {W : Cell d → ℝ}

noncomputable def partition (W : Cell d → ℝ) (N : ℕ) : ℝ :=
  ∫ x : Fin N → Cell d, Real.exp (gibbsEnergy W x) ∂Measure.pi fun _ => torusVolume d

noncomputable def gibbsDensity (W : Cell d → ℝ) (x : Fin N → Cell d) : ℝ :=
  Real.exp (gibbsEnergy W x) * (partition W N)⁻¹

namespace PairPotential

theorem weight_test (h : PairPotential W) (N : ℕ) :
    JointPeriodicTest (fun x : Fin N → Cell d => Real.exp (gibbsEnergy W x)) :=
  joint_of_periodic (h.energy_test N).1.exp
    (fun a x => congrArg Real.exp ((h.energy_test N).2.1 a x))

theorem partition_pos (h : PairPotential W) (N : ℕ) : 0 < partition W N :=
  integral_exp_pos (joint_integrable (h.weight_test N))

theorem density (h : PairPotential W) (N : ℕ) :
    StationaryDensity (gibbsDensity (N := N) W) := by
  refine ⟨joint_of_periodic ((h.weight_test N).1.mul contDiff_const) ?_, ?_, ?_⟩
  · exact fun a x => congrArg (fun z => z * (partition W N)⁻¹) ((h.weight_test N).2.1 a x)
  · exact fun _ => mul_pos (Real.exp_pos _) (inv_pos.mpr (h.partition_pos N))
  · unfold gibbsDensity
    rw [integral_mul_const]
    exact mul_inv_cancel₀ (h.partition_pos N).ne'

theorem density_partial (h : PairPotential W) (i : Fin N) (j : Fin d) (x : Fin N → Cell d) :
    jointPartial i j (gibbsDensity W) x =
      gibbsDensity W x * particleRow (gibbsKernel W j) i (0, x) := by
  unfold gibbsDensity
  rw [jointPartial_mul_const (h.weight_test N), ← h.energy_partial]
  dsimp only
  rw [jointPartial,
    fderiv_exp ((h.energy_test N).1.differentiable (by simp) x),
    ContinuousLinearMap.smul_apply, smul_eq_mul, jointPartial, mul_right_comm]

theorem balance (h : PairPotential W) (N : ℕ) :
    ∃ B, DetailedBalance (gibbsDensity (N := N) W) (gibbsKernel W) B := by
  obtain ⟨B, _, hs⟩ := h.split
  exact ⟨B, h.density N, hs, h.density_partial⟩

end PairPotential
end JabinWang.Checks
