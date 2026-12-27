import JabinWang.TaylorGreenModes

/-!
# Space and time derivatives of the four Taylor–Green profiles
-/

namespace JabinWang
namespace TaylorGreen

open MeasureTheory Set Filter Fluid SquareGreen
open Waves (k k_pos)
open scoped ContDiff Topology

noncomputable section

variable {σ T t : ℝ}

/-- Four separated modes. The first is the stream profile. -/
def ss (σ : ℝ) := amplitude σ * (sine 0 * sine 1)
def sc (σ : ℝ) := amplitude σ * (sine 0 * cosine 1)
def cs (σ : ℝ) := amplitude σ * (cosine 0 * sine 1)
def cc (σ : ℝ) := amplitude σ * (cosine 0 * cosine 1)

theorem ss_smooth (σ : ℝ) : Smooth (ss σ) :=
  (amplitude_smooth σ).mul ((sine_smooth 0).mul (sine_smooth 1))

theorem sc_smooth (σ : ℝ) : Smooth (sc σ) :=
  (amplitude_smooth σ).mul ((sine_smooth 0).mul (cosine_smooth 1))

theorem cs_smooth (σ : ℝ) : Smooth (cs σ) :=
  (amplitude_smooth σ).mul ((cosine_smooth 0).mul (sine_smooth 1))

theorem cc_smooth (σ : ℝ) : Smooth (cc σ) :=
  (amplitude_smooth σ).mul ((cosine_smooth 0).mul (cosine_smooth 1))

private theorem differentiate (σ : ℝ) (v : Point) {f g : Scalar}
    (hf : Smooth f) (hg : Smooth g) :
    D v (amplitude σ * (f * g)) =
      D v (amplitude σ) * (f * g) + amplitude σ * (D v f * g + f * D v g) := by
  rw [(amplitude_smooth σ).D_mul (hf.mul hg), hf.D_mul hg]

theorem dx_ss (σ : ℝ) : dx (ss σ) = k • cs σ := by
  rw [dx, ss, differentiate _ _ (sine_smooth 0) (sine_smooth 1)]
  funext z
  simp [amplitude_space, sine_space, cs]

theorem dy_ss (σ : ℝ) : dy (ss σ) = k • sc σ := by
  rw [dy, ss, differentiate _ _ (sine_smooth 0) (sine_smooth 1)]
  funext z
  simp [amplitude_space, sine_space, sc]

theorem dt_ss (σ : ℝ) : dt (ss σ) = (-2 * k ^ 2 * σ) • ss σ := by
  rw [dt, ss, differentiate _ _ (sine_smooth 0) (sine_smooth 1)]
  simp only [amplitude_time, sine_time, mul_zero, zero_mul, add_zero, smul_mul_assoc]

theorem dx_sc (σ : ℝ) : dx (sc σ) = k • cc σ := by
  rw [dx, sc, differentiate _ _ (sine_smooth 0) (cosine_smooth 1)]
  funext z
  simp [amplitude_space, sine_space, cosine_space, cc]

theorem dy_sc (σ : ℝ) : dy (sc σ) = (-k) • ss σ := by
  rw [dy, sc, differentiate _ _ (sine_smooth 0) (cosine_smooth 1)]
  funext z
  simp [amplitude_space, sine_space, cosine_space, ss]

theorem dt_sc (σ : ℝ) : dt (sc σ) = (-2 * k ^ 2 * σ) • sc σ := by
  rw [dt, sc, differentiate _ _ (sine_smooth 0) (cosine_smooth 1)]
  simp only [amplitude_time, sine_time, cosine_time, mul_zero, zero_mul, add_zero, smul_mul_assoc]

theorem dx_cs (σ : ℝ) : dx (cs σ) = (-k) • ss σ := by
  rw [dx, cs, differentiate _ _ (cosine_smooth 0) (sine_smooth 1)]
  funext z
  simp [amplitude_space, cosine_space, sine_space, ss]

theorem dy_cs (σ : ℝ) : dy (cs σ) = k • cc σ := by
  rw [dy, cs, differentiate _ _ (cosine_smooth 0) (sine_smooth 1)]
  funext z
  simp [amplitude_space, cosine_space, sine_space, cc]

theorem dt_cs (σ : ℝ) : dt (cs σ) = (-2 * k ^ 2 * σ) • cs σ := by
  rw [dt, cs, differentiate _ _ (cosine_smooth 0) (sine_smooth 1)]
  simp only [amplitude_time, cosine_time, sine_time, mul_zero, zero_mul, add_zero, smul_mul_assoc]

theorem dx_cc (σ : ℝ) : dx (cc σ) = (-k) • sc σ := by
  rw [dx, cc, differentiate _ _ (cosine_smooth 0) (cosine_smooth 1)]
  funext z
  simp [amplitude_space, cosine_space, sc]

theorem dy_cc (σ : ℝ) : dy (cc σ) = (-k) • cs σ := by
  rw [dy, cc, differentiate _ _ (cosine_smooth 0) (cosine_smooth 1)]
  funext z
  simp [amplitude_space, cosine_space, cs]

end

end TaylorGreen

end JabinWang
