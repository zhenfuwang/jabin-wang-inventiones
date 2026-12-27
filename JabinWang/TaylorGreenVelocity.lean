import JabinWang.TaylorGreenProfiles
import JabinWang.FluidMean

/-!
# The Taylor–Green velocity, vorticity, and exact Biot–Savart reconstruction
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}

def velocity (σ : ℝ) : Velocity := fun j =>
  if j = 0 then sc σ else (-1 : ℝ) • cs σ

def vorticity (σ : ℝ) := (2 * k) • ss σ

theorem velocity_zero (σ : ℝ) : velocity σ 0 = sc σ := rfl

theorem velocity_one (σ : ℝ) : velocity σ 1 = (-1 : ℝ) • cs σ := rfl

theorem velocity_smooth (σ : ℝ) : SmoothVelocity (velocity σ) := by
  intro i
  unfold velocity
  split
  · exact sc_smooth _
  exact (cs_smooth _).smul _

theorem vorticity_smooth (σ : ℝ) : Smooth (vorticity σ) := (ss_smooth _).smul _

theorem dx_smul {f : Scalar} (hf : Smooth f) (a : ℝ) : dx (a • f) = a • dx f :=
  hf.D_smul _ _

theorem dy_smul {f : Scalar} (hf : Smooth f) (a : ℝ) : dy (a • f) = a • dy f :=
  hf.D_smul _ _

theorem dt_smul {f : Scalar} (hf : Smooth f) (a : ℝ) : dt (a • f) = a • dt f :=
  hf.D_smul _ _

theorem incompressible (σ : ℝ) : divergence (velocity σ) = 0 := by
  rw [divergence, velocity_zero, velocity_one, dx_sc,
    dy_smul (cs_smooth σ), dy_cs]
  ext z
  simp

theorem curl_velocity (σ : ℝ) : curl (velocity σ) = vorticity σ := by
  rw [curl, velocity_one, velocity_zero, dx_smul (cs_smooth σ), dx_cs, dy_sc, vorticity]
  ext z
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem mean_velocity (σ t : ℝ) (j : Fin 2) : mean (velocity σ j) t = 0 := by
  fin_cases j
  · have h : mean (dy (ss σ)) t = 0 := (ss_smooth σ).mean_partial 1 t
    rw [dy_ss, mean_smul] at h
    exact (mul_eq_zero.mp h).resolve_left k_pos.ne'
  have h : mean (dx (ss σ)) t = 0 := (ss_smooth σ).mean_partial 0 t
  rw [dx_ss, mean_smul] at h
  change mean ((-1 : ℝ) • cs σ) t = 0
  rw [mean_smul, (mul_eq_zero.mp h).resolve_left k_pos.ne', mul_zero]

theorem mean_vorticity (σ t : ℝ) : mean (vorticity σ) t = 0 := by
  rw [← curl_velocity]
  exact (velocity_smooth σ).mean_curl t

theorem induced_eq (σ : ℝ) : induced (vorticity σ) = velocity σ := by
  rw [← curl_velocity]
  funext j ⟨t,x⟩
  exact (velocity_smooth σ).recover (fun y => congrFun (incompressible σ) (t,y))
    (mean_velocity σ t) j x

theorem flow_eq (σ t : ℝ) (i : Fin 2) (x : Cell 2) :
    flow 1 (fun y => vorticity σ (t,y)) i x = velocity σ i (t,x) := by
  rw [← induced_flow (vorticity_smooth σ), induced_eq]

end

end TaylorGreen

end JabinWang
