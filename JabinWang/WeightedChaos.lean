import JabinWang.QuadraticChaos

/-!
# Marginal orders depending on the initial entropy and the diffusivity error
-/

namespace JabinWang
open Filter
open scoped Topology ENNReal

/-- The quadratic comparison can be multiplied by an arbitrary number
of observed particles. Each of its three weighted errors may converge
to zero at its own rate. -/
theorem tendsto_weighted_quadratic {m : ℕ → ℕ} {H τ : ℕ → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (hτ : Tendsto τ atTop (𝓝 σ))
    (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0))
    (hi : Tendsto (fun N => m N * H N) atTop (𝓝 0))
    (hdiff : Tendsto (fun N => m N * (σ - τ N) ^ 2) atTop (𝓝 0))
    (A L T : ℝ) :
    Tendsto (fun N => (m N : ℝ≥0∞) * ENNReal.ofReal
      (shiftedUpper N (H N) A (viscosityRate σ (τ N) L) T)) atTop (𝓝 0) := by
  have hb := ((hdiff.div (hτ.const_mul 2) (by positivity : 2 * σ ≠ 0)).mul_const (L ^ 2)).mul_const T
  have hu := ENNReal.tendsto_ofReal ((((hi.add hm).add hb).const_mul (Real.exp (A * T))).sub hm)
  simp only [zero_div, zero_mul, add_zero, mul_zero, sub_zero, ENNReal.ofReal_zero] at hu
  refine hu.congr' (Eventually.of_forall fun N => ?_)
  dsimp only [Pi.div_apply]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  unfold shiftedUpper viscosityRate
  ring

/-- Convert a weighted entropy bound into convergence of the marginal
error, uniformly in the choice of labels and in time. -/
theorem tendsto_of_weighted_KL {L H : ℕ → ℝ≥0∞} {m : ℕ → ℕ}
    (hh : Tendsto (fun N => (m N : ℝ≥0∞) * H N) atTop (𝓝 0))
    (hb : ∀ᶠ N in atTop, L N ≤ (2 * m N * H N) ^ (1 / 2 : ℝ)) :
    Tendsto L atTop (𝓝 0) := by
  have hu := (ENNReal.Tendsto.const_mul (a := 2) hh (Or.inr (by norm_num))).ennrpow_const (1 / 2 : ℝ)
  rw [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hb] with N hN
  simpa only [mul_assoc] using hN

end JabinWang
