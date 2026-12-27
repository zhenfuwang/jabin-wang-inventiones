import JabinWang.MarginalScale

/-!
# Polynomial rates imply the weighted observation conditions
-/

namespace JabinWang

open Filter Real
open scoped ENNReal Topology

variable {m : ℕ → ℕ} {j : ℕ} {H : ℕ → ℝ≥0∞} {σ : ℝ} {ν : ℕ → ℝ}

/-- Quadratic diffusivity control and an initial entropy budget imply
the weighted hypotheses. Both estimates may hold only eventually. -/
theorem MarginalScale.of_rate {K S : ℝ}
    (hp : ∀ᶠ N in atTop, 0 < m N) (ho : Tendsto (fun N => (m N : ℝ)^j / N) atTop (𝓝 0))
    (hi : ∀ᶠ N in atTop, H N ≤ ENNReal.ofReal (K / N))
    (hd : ∀ᶠ N in atTop, (σ - ν N)^2 ≤ S / N) :
    MarginalScale m j H σ ν := by
  have ht (C : ℝ) : Tendsto (fun N => (m N : ℝ)^j * (C / N)) atTop (𝓝 0) := by
    have hu := ho.mul_const C
    rw [zero_mul] at hu
    exact hu.congr' (Eventually.of_forall fun _ => by ring)
  refine ⟨hp, ho, ?_, ?_⟩
  · have hu := ENNReal.tendsto_ofReal (ht K)
    rw [ENNReal.ofReal_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hi] with N hN
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    exact mul_le_mul_of_nonneg_left hN (zero_le _)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht S)
      (Eventually.of_forall fun N => by positivity) ?_
    filter_upwards [hd] with N hN using mul_le_mul_of_nonneg_left hN (by positivity)

end JabinWang
