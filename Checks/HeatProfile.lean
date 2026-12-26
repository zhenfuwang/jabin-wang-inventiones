import Checks.RepulsiveCosine
import JabinWang.SmoothReferenceFlux

/-!
# A nonstationary reference on the two-dimensional torus

The first nonconstant vertical Fourier mode decays under the heat
flow. It gives a positive probability density with a nonzero spatial
derivative and a nonzero time derivative at every finite time.
-/

namespace JabinWang.Checks
open MeasureTheory Set Real
open scoped ContDiff

noncomputable def heatAmplitude (σ s : ℝ) := Real.exp (-(2 * π)^2 * σ * s) / 2

noncomputable def heatProfile (σ s : ℝ) (x : Cell 2) :=
  1 + heatAmplitude σ s * cosinePotential 1 x

variable {σ t s : ℝ}

theorem heatAmplitude_pos (σ s : ℝ) : 0 < heatAmplitude σ s := by
  unfold heatAmplitude
  positivity

theorem heat_bounds (hσ : 0 < σ) (hs : 0 ≤ s) (x : Cell 2) :
    1 / 2 ≤ heatProfile σ s x ∧ heatProfile σ s x ≤ 3 / 2 := by
  have ha : heatAmplitude σ s ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hσ.le) hs
  have hb := mul_le_mul_of_nonneg_left (neg_one_le_cos (x 1 * (2 * π))) (heatAmplitude_pos σ s).le
  have hc := mul_le_mul_of_nonneg_left (cos_le_one (x 1 * (2 * π))) (heatAmplitude_pos σ s).le
  unfold heatProfile cosinePotential
  constructor <;> linarith

theorem heat_reference (hσ : 0 < σ) (t : ℝ) :
    SmoothReference (heatProfile σ) t (1 / 2) := by
  have hc := cosine_pair (1 : Fin 2)
  refine ⟨?_, fun s b x => ?_, fun s hs x => (heat_bounds hσ hs.1 x).1, fun s _ => ?_⟩
  · have ha : ContDiff ℝ ∞ (fun z : ℝ × Cell 2 => heatAmplitude σ z.1) := by
      unfold heatAmplitude
      fun_prop
    exact contDiff_const.add (ha.mul (hc.test.1.comp contDiff_snd))
  · unfold heatProfile
    rw [hc.test.2 b x]
  · have hm : ∫ x, cosinePotential (1 : Fin 2) x ∂torusVolume 2 = 0 := by
      simpa [repulsiveCosine, integral_neg] using repulsive_mean (1 : Fin 2)
    unfold heatProfile
    rw [integral_add (integrable_const _) (hc.test.integrable.const_mul _), integral_const_mul, hm]
    simp

theorem heat_time (σ s : ℝ) (x : Cell 2) :
    deriv (fun u => heatProfile σ u x) s =
      -(2 * π)^2 * σ * heatAmplitude σ s * cosinePotential 1 x := by
  have hd := (((((hasDerivAt_id' s).const_mul (-(2 * π)^2 * σ)).exp).div_const 2).mul_const
    (cosinePotential (1 : Fin 2) x)).const_add 1
  unfold heatProfile heatAmplitude
  rw [hd.deriv]
  ring

theorem heat_horizontal (σ s : ℝ) : cellPartial 0 (heatProfile σ s) = 0 := by
  funext x
  have hd := ((((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul_const (2 * π)).cos).const_mul
    (heatAmplitude σ s)).const_add 1
  rw [cellPartial, show fderiv ℝ (heatProfile σ s) x = _ from hd.fderiv]
  simp

theorem heat_vertical (σ s : ℝ) : cellPartial 1 (heatProfile σ s) =
    fun x => (-heatAmplitude σ s * (2 * π)) * Real.sin (x 1 * (2 * π)) := by
  funext x
  have hd := ((((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul_const (2 * π)).cos).const_mul
    (heatAmplitude σ s)).const_add 1
  rw [cellPartial, show fderiv ℝ (heatProfile σ s) x = _ from hd.fderiv]
  simp
  ring

theorem heat_equation (σ s : ℝ) (x : Cell 2) :
    deriv (fun u => heatProfile σ u x) s =
      σ * ∑ j, cellPartial j (cellPartial j (heatProfile σ s)) x := by
  have hd := (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul_const (2 * π)).sin).const_mul
    (-heatAmplitude σ s * (2 * π))
  rw [heat_time, Fin.sum_univ_two, heat_horizontal, heat_vertical, cellPartial, cellPartial, hd.fderiv]
  simp [cosinePotential]
  ring

theorem heat_peak (σ s : ℝ) : 1 < heatProfile σ s 0 := by
  simpa [heatProfile, cosinePotential] using heatAmplitude_pos σ s

theorem heat_changes (hσ : 0 < σ) (s : ℝ) :
    deriv (fun u => heatProfile σ u 0) s < 0 ∧
      cellPartial 1 (heatProfile σ s) (fun _ => 1 / 4) < 0 := by
  rw [heat_time, heat_vertical]
  simp only [cosinePotential, Pi.zero_apply, zero_mul, Real.cos_zero, mul_one,
    show (1 : ℝ) / 4 * (2 * π) = π / 2 by ring, Real.sin_pi_div_two, neg_mul,
    neg_lt_zero]
  have := heatAmplitude_pos σ s
  constructor <;> positivity

end JabinWang.Checks
