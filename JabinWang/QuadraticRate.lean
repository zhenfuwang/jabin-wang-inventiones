import JabinWang.Theorem1Quadratic
import JabinWang.EntropyRate

/-!
# Rates with a quadratic diffusivity error

An error of order one over the square root of the particle count now
suffices for a relative entropy bound of order one over that count.
The constant is uniform in the external field.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {κ : KernelDistribution d} {t s σ σN c θ A b H H₀ S L : ℝ}

theorem shiftedUpper_time (hH : 0 ≤ H₀) (ha : 0 ≤ A) (hb : 0 ≤ b) (hs : s ∈ Icc 0 t) :
    shiftedUpper N H₀ A b s ≤ shiftedUpper N H₀ A b t := by
  obtain ⟨hs, hst⟩ := hs
  unfold shiftedUpper
  gcongr

/-- Subtract the finite shift from both sides before taking the supremum. -/
theorem QuadraticEstimate.intervalKL_le (hu : QuadraticEstimate ρ q r v κ t σ σN c)
    (hN : 0 < N) (hθ : 0 < θ) (hσN : θ ≤ σN)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞) :
    let G := FirstOrder.size r t
    let H := (particleKL (torusVolume d) (ρ 0) (r 0)).toReal
    intervalKL q v t ≤ ENNReal.ofReal (shiftedUpper N H (FirstOrder.quadraticGrowth κ θ c G)
      (viscosityRate σ σN (d * (G / c))) t) := by
  intro G H
  let A := FirstOrder.quadraticGrowth κ θ c G
  let b := viscosityRate σ σN (d * (G / c))
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have ha : 0 ≤ A := FirstOrder.quadraticGrowth_nonneg _ hθ _ _
  have hb : 0 ≤ b := viscosityRate_nonneg _ _ (hθ.trans_le hσN)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine iSup₂_le fun s hs => ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (shiftedUpper_time (N := N) hH ha hb hs))
  have hfin : (1 : ℝ≥0∞) / N ≠ ∞ :=
    (ENNReal.div_lt_top ENNReal.one_ne_top (by exact_mod_cast hN.ne')).ne
  apply ENNReal.le_of_add_le_add_right hfin
  refine (hu θ hθ hσN s hs).trans ?_
  have he : ENNReal.ofReal (shiftedUpper N H A b s + 1 / N) =
      ENNReal.ofReal (Real.exp (A * s)) *
        (particleKL (torusVolume d) (ρ 0) (r 0) + 1 / N + ENNReal.ofReal (b * s)) := by
    rw [shiftedUpper, sub_add_cancel, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_add (by positivity) (mul_nonneg hb hs.1),
      ENNReal.ofReal_add hH (by positivity), ENNReal.ofReal_div_of_pos hn]
    simp [H, ENNReal.ofReal_toReal h0]
  refine he.ge.trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_one, ENNReal.ofReal_natCast]

/-- The subtraction of one records the retained shift. The constant
vanishes for product initial data with equal diffusivities and zero
kernel norm when the input bounds H and S are both zero. -/
noncomputable def quadraticRateConstant (H S A L θ t : ℝ) : ℝ :=
  Real.exp (A * t) * (H + 1 + S / (2 * θ) * L ^ 2 * t) - 1

theorem quadraticRateConstant_nonneg (hH : 0 ≤ H) (hS : 0 ≤ S) (ha : 0 ≤ A) (hθ : 0 < θ)
    (ht : 0 ≤ t) : 0 ≤ quadraticRateConstant H S A L θ t := by
  apply sub_nonneg.mpr
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (mul_nonneg ha ht))
    (by linarith only [hH, show 0 ≤ S / (2 * θ) * L ^ 2 * t by positivity])

theorem shiftedUpper_rate (ht : 0 ≤ t) (hθ : 0 < θ) (hσN : θ ≤ σN)
    (h0 : H₀ ≤ H / N) (hS : (σ - σN) ^ 2 ≤ S / N) :
    shiftedUpper N H₀ A (viscosityRate σ σN L) t ≤ quadraticRateConstant H S A L θ t / N := by
  have hs : (0 : ℝ) ≤ S / N := (sq_nonneg _).trans hS
  have hd : (σ - σN) ^ 2 / (2 * σN) ≤ S / N / (2 * θ) := by gcongr
  unfold shiftedUpper quadraticRateConstant viscosityRate
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0 le_rfl)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (sq_nonneg L)) ht))
    (Real.exp_pos _).le) le_rfl).trans_eq ?_
  ring

theorem QuadraticEstimate.rate (hu : QuadraticEstimate ρ q r v κ t σ σN c)
    (hN : 0 < N) (ht : 0 ≤ t) (hθ : 0 < θ) (hσN : θ ≤ σN) (hH : 0 ≤ H)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hS : (σ - σN) ^ 2 ≤ S / N) :
    let G := FirstOrder.size r t
    let A := FirstOrder.quadraticGrowth κ θ c G
    let C := quadraticRateConstant H S A (d * (G / c)) θ t
    intervalKL q v t ≤ ENNReal.ofReal (C / N) := by
  intro G A C
  have hi := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h0).trans_eq
    (ENNReal.toReal_ofReal (by positivity : 0 ≤ H / N))
  exact (hu.intervalKL_le hN hθ hσN (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0)).trans
    (ENNReal.ofReal_le_ofReal (shiftedUpper_rate ht hθ hσN hi hS))

end JabinWang
