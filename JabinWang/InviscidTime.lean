import JabinWang.AlmostEverywhereTime

/-!
# The scalar time comparison for Section 2.7

Completing the square in the particle score gives the exact error
coefficient. When both diffusivities vanish no score is required.
The time factor in the viscosity contribution is retained.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Real

variable {σ τ G H₀ M K t s : ℝ} {N : ℕ}

noncomputable def tilt (σ τ : ℝ) := (σ + τ) / (2 * τ)

noncomputable def mismatch (σ τ : ℝ) := (σ - τ) ^ 2 / (4 * τ)

theorem mismatch_nonneg (σ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ mismatch σ τ := by
  unfold mismatch
  positivity

theorem tilt_eq (hz : τ = 0 → σ = 0) :
    2 * τ * tilt σ τ = σ + τ ∧ τ * tilt σ τ ^ 2 - σ = mismatch σ τ := by
  by_cases h : τ = 0
  · simp [h, hz h, mismatch]
  unfold tilt mismatch
  constructor
  · field_simp
  · field_simp
    ring

theorem mismatch_le (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hle : σ ≤ 2 * τ) :
    mismatch σ τ ≤ |σ - τ| / 4 := by
  rcases hτ.eq_or_lt with h | h
  · simp [← h, mismatch]
    positivity
  unfold mismatch
  have hm : |σ - τ| ≤ τ := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sq_abs, sq, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  linarith only [mul_le_mul_of_nonneg_left hm (abs_nonneg (σ - τ))]

noncomputable def upper (N : ℕ) (H₀ M K σ τ G s : ℝ) :=
  exp (M * K * s) * (H₀ + 1 / N + mismatch σ τ * G ^ 2 * s)

theorem comparison {H I : ℝ → ℝ}
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hH : IntervalIntegrable H volume 0 t)
    (hI : IntervalIntegrable I volume 0 t)
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      H s ≤ H 0 + mismatch σ τ * G ^ 2 * s - ∫ q in (0 : ℝ)..s, I q)
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 t), |I s| ≤ M * K * (H s + 1 / (N : ℝ))) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), H s + 1 / (N : ℝ) ≤ upper N (H 0) M K σ τ G s := by
  have he := mul_nonneg (mismatch_nonneg σ hτ) (sq_nonneg G)
  unfold upper
  have hupp := entropy_gronwall_ae (N := N) (a := 0) ht he (mul_nonneg hM hK) hH
  simp only [zero_add] at hupp
  apply hupp
  filter_upwards [hb, ae_restrict_mem measurableSet_Icc] with s hs hu
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hu.2
  have hv : Set.uIcc 0 s ⊆ Set.uIcc 0 t := by
    rwa [uIcc_of_le hu.1, uIcc_of_le ht]
  have hle : ∀ᵐ q ∂volume.restrict (Icc 0 s), -I q ≤ M * K * (H q + 1 / (N : ℝ)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hi] with q hq
    exact (neg_le_abs _).trans hq
  have hi' : IntervalIntegrable (fun q => H q + 1 / (N : ℝ)) volume 0 s :=
    (hH.mono_set hv).add intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_ae_restrict hu.1
    (hI.mono_set hv).neg (hi'.const_mul (M * K)) hle
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hm
  rw [sub_eq_add_neg] at hs
  exact hs.trans (add_le_add_left hm _)

theorem upper_finite_horizon (hH : 0 ≤ H₀) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hle : σ ≤ 2 * τ) (hs : s ∈ Icc 0 t) (N : ℕ) :
    let C := M + G ^ 2 * t / 4
    upper N H₀ M K σ τ G s ≤
      exp (C * K * s) * (H₀ + 1 / N + C * (1 + K * s) * |σ - τ|) := by
  intro C
  have hs' := hs.1
  have ht := hs'.trans hs.2
  have hC : 0 ≤ C := by unfold C; positivity
  have hc : M ≤ C := le_add_of_nonneg_right (by positivity)
  have hl : G ^ 2 * t / 4 ≤ C * (1 + K * s) :=
    (le_add_of_nonneg_left hM).trans (le_mul_of_one_le_right hC (le_add_of_nonneg_right
      (mul_nonneg hK hs')))
  have ha := mismatch_nonneg σ hτ
  unfold upper
  refine mul_le_mul (exp_le_exp.mpr (by gcongr)) (add_le_add_left ?_ _) (by positivity)
    (exp_pos _).le
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (mismatch_le hσ hτ hle) (sq_nonneg G))
    hs.2 hs' (by positivity)) ?_
  linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg (σ - τ))]

end JabinWang.Inviscid
