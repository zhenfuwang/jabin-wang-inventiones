import JabinWang.TaylorGreenVelocity
import JabinWang.FluidPressure

/-!
# Exact pressure and momentum balance for the decaying Taylor–Green vortex
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}

/-- In the convention of (5) this is minus the usual physical pressure.
Using the two squared modes fixes the spatial mean at zero. -/
def pressure (σ : ℝ) : Scalar := (1 / 2 : ℝ) • (ss σ * ss σ - cc σ * cc σ)

theorem smooth_pressure (σ : ℝ) : Smooth (pressure σ) :=
  (((ss_smooth σ).mul (ss_smooth σ)).sub ((cc_smooth σ).mul (cc_smooth σ))).smul _

theorem pressure_derivative (σ : ℝ) (v : Point) :
    D v (pressure σ) =
      ss σ * D v (ss σ) - cc σ * D v (cc σ) := by
  have ha := ss_smooth σ
  have hb := cc_smooth σ
  rw [pressure, ((ha.mul ha).sub (hb.mul hb)).D_smul, (ha.mul ha).D_sub (hb.mul hb),
    ha.D_mul ha, hb.D_mul hb]
  ext z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem transport_pressure (σ : ℝ) (i : Fin 2) :
    transport (velocity σ) (velocity σ i) = D (spaceAxis i) (pressure σ) := by
  rw [pressure_derivative]
  fin_cases i
  · change transport (velocity σ) (velocity σ 0) = ss σ * dx (ss σ) - cc σ * dx (cc σ)
    rw [transport, velocity_zero, velocity_one, dx_sc, dy_sc, dx_ss, dx_cc]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change transport (velocity σ) (velocity σ 1) = ss σ * dy (ss σ) - cc σ * dy (cc σ)
  rw [transport, velocity_zero, velocity_one, dx_smul (cs_smooth σ),
    dy_smul (cs_smooth σ), dx_cs, dy_cs, dy_ss, dy_cc]
  ext z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem heat (σ : ℝ) (i : Fin 2) :
    dt (velocity σ i) = σ • laplace (velocity σ i) := by
  fin_cases i
  · change dt (sc σ) = σ • laplace (sc σ)
    rw [laplace, dt_sc, dx_sc, dy_sc, dx_smul (cc_smooth σ), dy_smul (ss_smooth σ),
      dx_cc, dy_ss]
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change dt ((-1 : ℝ) • cs σ) = σ • laplace ((-1 : ℝ) • cs σ)
  rw [laplace, dt_smul (cs_smooth σ), dt_cs, dx_smul (cs_smooth σ), dy_smul (cs_smooth σ),
    dx_smul (f := dx (cs σ)) ((cs_smooth σ).derivative _), dy_smul (f := dy (cs σ)) ((cs_smooth σ).derivative _),
    dx_cs, dy_cs, dx_smul (ss_smooth σ), dy_smul (cc_smooth σ), dx_ss, dy_cc]
  ext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem equation5 (σ T : ℝ) : Equation5 (velocity σ) (pressure σ) σ T := by
  intro t _
  refine ⟨fun x => congrFun (incompressible σ) (t,x), fun i x => ?_⟩
  rw [momentum, imbalance, heat, transport_pressure, add_sub_cancel_left]

theorem mean_pressure (σ t : ℝ) : mean (pressure σ) t = 0 := by
  have ha := (sc_smooth σ).mul (cc_smooth σ)
  have hb := (ss_smooth σ).mul (sc_smooth σ)
  have he : dx (sc σ * cc σ) + dy (ss σ * sc σ) = (-2 * k) • pressure σ := by
    have h₁ : dx (sc σ * cc σ) = dx (sc σ) * cc σ + sc σ * dx (cc σ) :=
      (sc_smooth σ).D_mul (cc_smooth σ) _
    have h₂ : dy (ss σ * sc σ) = dy (ss σ) * sc σ + ss σ * dy (sc σ) :=
      (ss_smooth σ).D_mul (sc_smooth σ) _
    rw [h₁, h₂, dx_sc, dx_cc, dy_ss, dy_sc, pressure]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hm := congrArg (fun f => mean f t) he
  dsimp only [dx, dy] at hm
  rw [(ha.derivative _).mean_add (hb.derivative _), ha.mean_partial, hb.mean_partial,
    mean_smul, zero_add] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left (mul_ne_zero (by norm_num) k_pos.ne')

theorem canonical_pressure (σ : ℝ) (ht : t ∈ Icc 0 T) (x : Cell 2) :
    Fluid.pressure (velocity σ) σ (t,x) = pressure σ (t,x) := by
  have hv := velocity_smooth σ
  have he := equation5 σ T
  have hh := pressure_solves hv (incompressible σ) (fun j s => mean_velocity σ s j)
    (fun _ hs => he.vorticity hv (smooth_pressure σ) hs)
  have h := pressure_unique (pressure_smooth hv σ) (smooth_pressure σ) hh he ht x
  rw [pressure_mean hv σ t, mean_pressure, sub_zero] at h
  exact sub_eq_zero.mp h

end

end TaylorGreen

end JabinWang
