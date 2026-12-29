import JabinWang.JFA.NoiseScale

/-!
# A one-step estimate for every positive moment order

A logarithm turns the change in the phase radius into a centered
linear term and a uniformly bounded quadratic error. Reflection
of the signs removes the linear term in expectation.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped RealInnerProductSpace

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {M k h τ : ℝ} (e : OrthonormalBasis (Fin d) ℝ V)

def kickRate (k M τ : ℝ) (d : ℕ) :=
  k * (2 * M + speed M τ d ^ 2) + (2 * k * d)^2 * τ

theorem kickRate_nonneg (hk : 0 ≤ k) (hM : 0 ≤ M) (hτ : 0 ≤ τ) (d : ℕ) :
    0 ≤ kickRate k M τ d := by unfold kickRate; positivity

def kicked (z : Phase V) (e : OrthonormalBasis (Fin d) ℝ V)
    (τ h : ℝ) (b : ι → V) (i : ι) (ω : ι × Fin d → Bool) : Phase V :=
  (z.1,z.2 + increment e h (amplitude τ h) b ω i)

private theorem kicked_radius (hτ : 0 ≤ τ) (hh : 0 < h) (hle : h ≤ 1)
    (z : Phase V) {b : ι → V} (i : ι) (hb : ‖b i‖ ≤ M) (ω : ι × Fin d → Bool) :
    phaseRadius (kicked z e τ h b i ω) - phaseRadius z ≤
      phaseRadius z * ((2*M + speed M τ d^2) * h +
        (2 * amplitude τ h * ⟪z.2,noise e ω i⟫) / phaseRadius z) := by
  have hb' := (le_abs_self _).trans ((abs_real_inner_le_norm z.2 (b i)).trans
    (mul_le_mul (speed_radius z) hb (norm_nonneg _) (phaseRadius_pos z).le))
  have hs := pow_le_pow_left₀ (norm_nonneg _) (increment_scale e hτ hh hle ω i hb) 2
  rw [mul_pow,Real.sq_sqrt hh.le] at hs
  have hsq := hs.trans (le_mul_of_one_le_left (by positivity) (phaseRadius_one z))
  rw [mul_add (phaseRadius z), mul_div_cancel₀ _ (phaseRadius_pos z).ne']
  have he : phaseRadius (kicked z e τ h b i ω) - phaseRadius z =
      2 * (h * ⟪z.2,b i⟫ + amplitude τ h * ⟪z.2,noise e ω i⟫) +
        ‖increment e h (amplitude τ h) b ω i‖^2 := by
    simp only [kicked,phaseRadius,norm_add_sq_real,increment,inner_add_right,real_inner_smul_right]
    ring
  rw [he]
  linarith only [hsq,mul_le_mul_of_nonneg_left hb' hh.le]

theorem kicked_power [Fintype ι] [DecidableEq ι] (hk : 0 ≤ k) (hτ : 0 ≤ τ)
    (hh : 0 < h) (hle : h ≤ 1) (z : Phase V) {b : ι → V} (i : ι) (hb : ‖b i‖ ≤ M) :
    (𝔼 ω, phasePower k (kicked z e τ h b i ω)) ≤
      phasePower k z * Real.exp (kickRate k M τ d * h) := by
  let A := (2*M + speed M τ d^2) * h
  let r := amplitude τ h
  let f := fun ω => k * (2*r * ⟪z.2,noise e ω i⟫ / phaseRadius z)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he (ω) : f (reflect _ ω) = -f ω := by
    simp [f,reflect_noise,inner_neg_right,neg_div]
  have hf (ω) : |f ω| ≤ 2 * k * d * r := by
    have hb' := (abs_real_inner_le_norm z.2 (noise e ω i)).trans
      (mul_le_mul (speed_radius z) (noise_bound e ω i) (norm_nonneg _) (phaseRadius_pos z).le)
    simp only [f,abs_mul,abs_div,abs_of_nonneg hk,abs_of_nonneg hr,
      abs_of_nonneg (phaseRadius_pos z).le,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [← mul_div_assoc, div_le_iff₀ (phaseRadius_pos z)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 2*r)) hk).trans_eq (by ring)
  have hmg := reflected_exp he hf
  have hpt (ω) : phasePower k (kicked z e τ h b i ω) ≤
      phasePower k z * Real.exp (k*A) * Real.exp (f ω) := by
    rw [mul_assoc,← Real.exp_add]
    have h := radius_power_le (phaseRadius_pos z) (phaseRadius_pos _) hk
      (kicked_radius e hτ hh hle z i hb ω)
    rw [mul_add k] at h
    exact h
  refine (Finset.expect_le_expect (s := Finset.univ) (fun ω _ => hpt ω)).trans ?_
  rw [← Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left hmg (mul_nonneg (phasePower_pos k z).le
    (Real.exp_pos _).le)).trans_eq ?_
  have hr2 : r^2 = 2*τ*h := Real.sq_sqrt (by positivity)
  rw [mul_assoc,← Real.exp_add, mul_pow (2*k*d) r, hr2]
  unfold kickRate A
  ring_nf

theorem streamed_power (hk : 0 ≤ k) (hh : 0 < h) (hle : h ≤ 1) (z : Phase V) :
    phasePower k (z.1 + h • z.2,z.2) ≤ phasePower k z * Real.exp (2*k*h) := by
  rw [show 2*k*h = k*(2*h) by ring]
  refine radius_power_le (phaseRadius_pos _) (phaseRadius_pos _) hk ?_
  have hi : 2*⟪z.1,z.2⟫ ≤ ‖z.1‖^2 + ‖z.2‖^2 := by
    nlinarith [(le_abs_self _).trans (abs_real_inner_le_norm z.1 z.2),
      sq_nonneg (‖z.1‖ - ‖z.2‖)]
  simp only [phaseRadius,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg hh.le,mul_pow]
  linarith only [hh, mul_le_mul_of_nonneg_left hi hh.le,
    mul_nonneg hh.le (sq_nonneg ‖z.1‖),
    mul_le_mul_of_nonneg_right (show h^2 ≤ h by nlinarith) (sq_nonneg ‖z.2‖)]

end
end JabinWang.JFA.Split
