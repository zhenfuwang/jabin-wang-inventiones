import Checks.HeatTensors
import JabinWang.TensorDistance
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# A family of initial data at the entropy scale of Corollary 1

Start the heat mode at a different time for each particle count.
The initial amplitude is 1/(2√N), while the diffusivity is always one.
-/

namespace JabinWang.Checks.SharpHeat
open MeasureTheory Set Real
open scoped RealInnerProductSpace ContDiff

variable {N k : ℕ} {t s : ℝ}

theorem cosine_mode : CenteredMode (torusVolume 2) (cosinePotential 1) := by
  refine ⟨(cosine_pair (1 : Fin 2)).test.1.continuous.measurable,
    fun _ => abs_cos_le_one _, ?_, cosine_second_moment _⟩
  simpa [repulsiveCosine, integral_neg] using repulsive_mean (1 : Fin 2)

noncomputable def delay (N : ℕ) := Real.log (√N) / (2 * π) ^ 2

theorem delay_nonneg (hN : 0 < N) : 0 ≤ delay N := by
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_nonneg (Real.log_nonneg (Real.one_le_sqrt.mpr h)) (sq_nonneg _)

noncomputable def profile (N : ℕ) (s : ℝ) := heatProfile 1 (s + delay N)

noncomputable def amplitude (N : ℕ) (s : ℝ) := heatAmplitude 1 s / √N

theorem profile_eq (hN : 0 < N) (s : ℝ) :
    profile N s = tilt (cosinePotential 1) (amplitude N s) := by
  have hn : 0 < √N := by positivity
  have hd : -(2 * π)^2 * 1 * (s + delay N) = -(2 * π)^2 * 1 * s - log (√N) := by
    unfold delay
    field_simp
    ring
  have he : heatAmplitude 1 (s + delay N) = amplitude N s := by
    rw [amplitude, heatAmplitude, heatAmplitude, hd, exp_sub, exp_log hn, div_right_comm]
  funext x
  simp only [profile, heatProfile, he, tilt]

theorem amplitude_pos (hN : 0 < N) (s : ℝ) : 0 < amplitude N s :=
  div_pos (heatAmplitude_pos _ _) (by positivity)

theorem amplitude_mono (N : ℕ) (hst : s ≤ t) : amplitude N t ≤ amplitude N s := by
  unfold amplitude heatAmplitude
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (by rw [mul_one]; exact neg_nonpos.mpr (sq_nonneg _)))

theorem amplitude_zero (N : ℕ) : amplitude N 0 = 1 / 2 / √N := by
  simp [amplitude, heatAmplitude]

theorem amplitude_le (hN : 0 < N) (hs : 0 ≤ s) : amplitude N s ≤ 1 := by
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  refine (amplitude_mono N hs).trans ?_
  rw [amplitude_zero]
  exact (div_le_self (by norm_num) (Real.one_le_sqrt.mpr h)).trans (by norm_num)

theorem amplitude_square (N : ℕ) : amplitude N 0 ^ 2 = 1 / 4 / N := by
  rw [amplitude_zero, div_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem amplitude_small (hk : 0 < k) (hkN : k ≤ N) (hs : 0 ≤ s) :
    k * amplitude N s ^ 2 ≤ 1 := by
  have hN := hk.trans_le hkN
  have ha := pow_le_pow_left₀ (amplitude_pos hN s).le (amplitude_mono N hs) 2
  apply le_trans (mul_le_mul (Nat.cast_le.mpr hkN) ha (sq_nonneg _) (Nat.cast_nonneg _))
  rw [amplitude_square, mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]
  norm_num

private theorem shift {r : ℝ → Cell 2 → ℝ} {c b : ℝ}
    (h : SmoothReference r (t + b) c) (hb : 0 ≤ b) :
    SmoothReference (fun q => r (q + b)) t c := by
  have hi (q) (hq : q ∈ Icc 0 t) : q + b ∈ Icc 0 (t + b) :=
    ⟨add_nonneg hq.1 hb, add_le_add_right hq.2 _⟩
  have hd : ContDiff ℝ ∞ (fun z : ℝ × Cell 2 => (z.1 + b, z.2)) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  exact ⟨h.smooth.comp hd,
    fun q => h.periodic (q + b), fun q hq => h.lower _ (hi q hq),
    fun q hq => h.mass _ (hi q hq)⟩

theorem smooth (hN : 0 < N) (t : ℝ) : SmoothReference (profile N) t (1 / 2) := by
  unfold profile
  exact shift (heat_reference zero_lt_one (t + delay N)) (delay_nonneg hN)

theorem equation (N : ℕ) (t : ℝ) :
    PointwiseReferenceEquation 0 (shearField singularProfile) 0 (profile N) shearBasis 1 t := by
  refine ae_of_all _ fun s => ae_of_all _ fun x => ?_
  unfold profile
  rw [deriv_comp_add_const (fun u => heatProfile 1 u x), heat_equation]
  simp [Fin.sum_univ_two, heat_horizontal, shearField, real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal, kernelDiv]

end JabinWang.Checks.SharpHeat
