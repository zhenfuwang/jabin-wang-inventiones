import JabinWang.TaylorGreenDensity

/-!
# Values of the Taylor–Green solution and strict decay for positive viscosity
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}

/-- The center of one of the four cells in the periodic vortex. -/
def center : Cell 2 := fun _ => 1/4

theorem center_sine (i : Fin 2) : Waves.sine i center = 1 := by
  rw [Waves.sine, center, Waves.k, show (1 / 4 : ℝ) * (2 * Real.pi) = Real.pi / 2 by ring,
    Real.sin_pi_div_two]

theorem center_cosine (i : Fin 2) : Waves.cosine i center = 0 := by
  rw [Waves.cosine, center, Waves.k, show (1 / 4 : ℝ) * (2 * Real.pi) = Real.pi / 2 by ring,
    Real.cos_pi_div_two]

theorem pressure_center (σ t : ℝ) :
    pressure σ (t,center) = amplitude σ (t,center) ^ 2 / 2 := by
  simp [pressure, ss, cc, sine, cosine, center_sine, center_cosine]
  ring

theorem pressure_origin (σ t : ℝ) :
    pressure σ (t,0) = -(amplitude σ (t,0) ^ 2 / 2) := by
  simp [pressure, ss, cc, sine, cosine, Waves.sine, Waves.cosine]
  ring

theorem pressure_nonconstant (σ t : ℝ) : pressure σ (t,0) < pressure σ (t,center) := by
  rw [pressure_origin, pressure_center]
  have h := amplitude_pos σ (t,0)
  have h' := amplitude_pos σ (t,center)
  exact lt_trans (neg_neg_of_pos (by positivity)) (by positivity)

theorem velocity_value (σ t : ℝ) :
    velocity σ 0 (t, Pi.single 0 (1 / 4)) = amplitude σ (t,center) := by
  rw [velocity_zero]
  simp [sc, sine, cosine, Waves.sine, Waves.cosine, Waves.k, amplitude,
    show (4⁻¹ : ℝ) * (2 * Real.pi) = Real.pi / 2 by ring]

theorem density_center (σ t : ℝ) : density σ t center = 1 + amplitude σ (t,center) / 2 := by
  rw [density_eq, center_sine, center_sine, mul_one, mul_one]

theorem density_nonconstant (σ t : ℝ) : density σ t 0 < density σ t center := by
  rw [density_center, density_eq]
  simp [Waves.sine, amplitude_pos]

theorem strict_decay (hσ : 0 < σ) {s : ℝ} (hst : s < t) :
    density σ t center < density σ s center := by
  rw [density_center, density_center]
  have hk := k_pos
  have hs : -2 * k ^ 2 * σ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) hσ
  have h : amplitude σ (t,center) < amplitude σ (s,center) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hst hs)
  linarith

theorem stationary (t : ℝ) : density 0 t = density 0 0 := by
  funext x
  simp [density_eq, amplitude]

end

end TaylorGreen

end JabinWang
