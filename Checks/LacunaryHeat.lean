import Checks.LacunaryDensity
import JabinWang.SingularMoving

/-!
# Testing the heat equation one Fourier coefficient at a time
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


open SingularFlow

/-- The operator acting on a test of the vertical heat equation. -/
noncomputable def backward (σ : ℝ) (φ : ℝ × Cell 2 → ℝ) (z : ℝ × Cell 2) :=
  testTime φ z + σ * cellPartial 1 (cellPartial 1 (fun x => φ (z.1,x))) z.2

theorem backward_continuous (hφ : ContDiff ℝ ∞ φ) (σ : ℝ) :
    Continuous (backward σ φ) :=
  (testTime_continuous hφ).add (continuous_const.mul
    (smooth_cell_partial (smooth_cell_partial hφ 1) 1).continuous)

noncomputable def temporal (a : ℝ) (φ : ℝ × Cell 2 → ℝ) (z : ℝ × Cell 2) :=
  testTime φ z + a * φ z

theorem temporal_continuous (hφ : ContDiff ℝ ∞ φ) (a : ℝ) :
    Continuous (temporal a φ) :=
  (testTime_continuous hφ).add (continuous_const.mul hφ.continuous)

theorem fiber (hT : 0 ≤ T) (hφ : ContDiff ℝ ∞ φ) (hend : ∀ x, φ (T,x) = 0)
    (x : Cell 2) (a b : ℝ) :
    (∫ s in (0 : ℝ)..T, (b * exp (a * max s 0)) * temporal a φ (s,x)) =
      -(b * φ (0,x)) := by
  let u := fun s => (b * exp (a * s)) * φ (s,x)
  have hs : ContDiff ℝ ∞ (fun s => φ (s,x)) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hd (s) (h : s ∈ uIcc 0 T) : HasDerivAt u
      ((b * exp (a * max s 0)) * temporal a φ (s,x)) s := by
    rw [uIcc_of_le hT] at h
    rw [max_eq_left h.1]
    have hw := ((((hasDerivAt_id' s).const_mul a).exp).const_mul b).mul
      ((hs.differentiable (by simp) s).hasDerivAt)
    convert hw using 1
    unfold temporal testTime
    dsimp only
    ring
  have hc : Continuous (fun s => (b * exp (a * max s 0)) * temporal a φ (s,x)) :=
    Continuous.mul (by fun_prop)
      ((temporal_continuous hφ a).comp (continuous_id.prodMk continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp [u, hend]

theorem separated (hT : 0 ≤ T) (hφ : ContDiff ℝ ∞ φ) (hend : ∀ x, φ (T,x) = 0)
    (hψ : Continuous ψ) (a : ℝ) :
    (∫ s in (0 : ℝ)..T, ∫ x, (ψ x * exp (a * max s 0)) * temporal a φ (s,x)
      ∂torusVolume 2) = -(∫ x, ψ x * φ (0,x) ∂torusVolume 2) := by
  have hi : Continuous (fun z : ℝ × Cell 2 =>
      ψ z.2 * exp (a * max z.1 0) * temporal a φ z) :=
    Continuous.mul (by fun_prop) (temporal_continuous hφ a)
  rw [intervalIntegral_integral_swap (f := fun s x =>
    (ψ x * exp (a * max s 0)) * temporal a φ (s,x)) (continuous_cell_time_integrable hi hT)]
  simp_rw [fiber hT hφ hend, integral_neg]

theorem eigen_pair (hφ : ContDiff ℝ ∞ φ) (hper : SpacePeriodic φ)
    (n : ℕ) (σ s : ℝ) :
    (∫ x, mode σ s n x * backward σ φ (s,x) ∂torusVolume 2) =
      ∫ x, (gain n * wave n x * exp (-(frequency n)^2 * σ * max s 0)) *
        temporal (-(frequency n)^2 * σ) φ (s,x) ∂torusVolume 2 := by
  have ht := periodic_slice hφ hper s
  have hi : Integrable (fun x => wave n x * testTime φ (s,x)) (torusVolume 2) :=
    cell_integrable ((test n).1.continuous.mul
      ((testTime_continuous hφ).comp (continuous_const.prodMk continuous_id)))
  have hp := ((ht.partial 1).partial 1).integrable_mul_right (test n).integrable
  have hj := ht.integrable_mul_right (test n).integrable
  have hx (x) : gain n * wave n x * exp (-(frequency n)^2 * σ * max s 0) =
      mode σ s n x := mul_right_comm _ _ _
  simp only [hx, mode, mul_assoc (amplitude σ s n), integral_const_mul]
  simp only [backward, temporal, mul_add, mul_left_comm (wave n _) σ,
    mul_left_comm (wave n _) (-(frequency n)^2 * σ)]
  rw [integral_add hi (hp.const_mul _), integral_add hi (hj.const_mul _),
    integral_const_mul, integral_const_mul, eigen n ht]
  ring

theorem mode_heat (hT : 0 ≤ T) (hφ : ContDiff ℝ ∞ φ) (hper : SpacePeriodic φ)
    (hend : ∀ x, φ (T,x) = 0) (n : ℕ) (σ : ℝ) :
    (∫ s in (0 : ℝ)..T, ∫ x, mode σ s n x * backward σ φ (s,x) ∂torusVolume 2) =
      -(∫ x, mode σ 0 n x * φ (0,x) ∂torusVolume 2) := by
  simp_rw [eigen_pair hφ hper n σ]
  rw [separated hT hφ hend (continuous_const.mul (test n).1.continuous)]
  simp [mode, amplitude]

theorem unit_heat (hT : 0 ≤ T) (hφ : ContDiff ℝ ∞ φ) (hper : SpacePeriodic φ)
    (hend : ∀ x, φ (T,x) = 0) (σ : ℝ) :
    (∫ s in (0 : ℝ)..T, ∫ x, backward σ φ (s,x) ∂torusVolume 2) =
      -(∫ x, φ (0,x) ∂torusVolume 2) := by
  have h (s : ℝ) : (∫ x, backward σ φ (s,x) ∂torusVolume 2) =
      ∫ x, testTime φ (s,x) ∂torusVolume 2 := by
    have hi : Continuous (fun x => testTime φ (s,x)) :=
      (testTime_continuous hφ).comp (continuous_const.prodMk continuous_id)
    have hp := (periodic_slice hφ hper s).partial 1
    unfold backward
    rw [integral_add (cell_integrable hi) ((hp.partial 1).integrable.const_mul σ),
      integral_const_mul, hp.integral_partial, mul_zero, add_zero]
  simp_rw [h]
  simpa [temporal] using separated hT hφ hend (ψ := fun _ => 1) continuous_const 0

end Checks.Lacunary

end JabinWang
