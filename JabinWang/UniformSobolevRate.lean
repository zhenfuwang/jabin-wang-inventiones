import JabinWang.UniformGradient

/-!
# Marginal rates at constant density

For a uniform limit density the bound on each derivative is independent
of k. Summing k derivatives costs just a factor k.
-/

namespace JabinWang
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d k N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {t c B D : ℝ}

theorem MarginalGradientEstimates.uniform_rate
    (h : MarginalGradientEstimates ρ w e (fun _ _ => 1) t c)
    (hex : ExchangeableOn ρ t) (ht : 0 ≤ t) (hk : 0 < k) (hB : 0 ≤ B)
    (hb : essentialMarginalError k ρ (fun _ _ => 1) t ≤ ENNReal.ofReal (B * √((k : ℝ) / N)))
    (hi : fisherIntegral ρ w e (fun _ _ => 1) t ≤ D / N) :
    marginalDerivativeError k w e (fun _ _ => 1) t ≤ ENNReal.ofReal (√t * √D / √N) ∧
    marginalSobolevError k ρ w e (fun _ _ => 1) t ≤
      ENNReal.ofReal ((t * B + √t * √D) * (k / √N)) := by
  constructor
  · refine (h.uniform_derivative hex ht hi).trans_eq ?_
    rw [Real.sqrt_div' _ (Nat.cast_nonneg N), mul_div_assoc]
  · refine (h.uniform_sobolev hex ht (by positivity) hb hi).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.sqrt_div' _ (Nat.cast_nonneg N), Real.sqrt_div' _ (Nat.cast_nonneg N)]
    have hle : √k ≤ (k : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨Nat.cast_nonneg _, by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]⟩
    refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg N)) hB) ht) le_rfl).trans_eq ?_
    ring

theorem tendsto_of_uniform_sobolev_rate {Y : ℕ → ℝ≥0∞} {m : ℕ → ℕ}
    (hb : ∀ᶠ n in atTop, Y n ≤ ENNReal.ofReal (B * ((m n : ℝ) / √n)))
    (hm : Tendsto (fun n => (m n : ℝ) ^ 2 / n) atTop (𝓝 0)) :
    Tendsto Y atTop (𝓝 0) := by
  have hu := ENNReal.tendsto_ofReal (hm.sqrt.const_mul B)
  simp only [Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hb] with n hn
  simpa only [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] using hn

end JabinWang
