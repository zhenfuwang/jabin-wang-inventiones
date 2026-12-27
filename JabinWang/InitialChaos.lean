import JabinWang.InitialEstimates
import JabinWang.WeightedChaos

/-!
# Propagation of chaos for the constructed particle flows
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}

namespace InitialFamily

variable {Regular : (ℝ → Cell d → ℝ) → Prop}
variable {m : ℕ → ℕ} (h : InitialFamily p ρ r v e F f κ T σ c τ Regular)
include h

theorem weighted (hτ : Tendsto τ atTop (𝓝 σ))
    (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0))
    (hi : Tendsto (fun N => m N * (particleKL (torusVolume d) (p N) (r 0)).toReal) atTop (𝓝 0))
    (hdiff : Tendsto (fun N => m N * (σ - τ N) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N => (m N : ℝ≥0∞) * intervalKL (ρ N) v T) atTop (𝓝 0) := by
  let G := FirstOrder.size r T
  let A := FirstOrder.quadraticGrowth κ (σ / 2) c G
  have hu := tendsto_weighted_quadratic h.diffusion hτ hm hi hdiff A (d * (G / c)) T
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_gt_atTop 0, hτ.eventually (lt_mem_nhds (half_lt_self h.diffusion))]
    with N hn ht
  exact mul_le_mul_of_nonneg_left (h.quadratic_bound hn (half_pos h.diffusion) ht.le) (zero_le _)

theorem growing (hτ : Tendsto τ atTop (𝓝 σ))
    (he : ∀ᶠ N in atTop, ExchangeableDensity (torusVolume d) (p N))
    (hp : ∀ᶠ N in atTop, 0 < m N) (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0))
    (hi : Tendsto (fun N => m N * (particleKL (torusVolume d) (p N) (r 0)).toReal) atTop (𝓝 0))
    (hdiff : Tendsto (fun N => m N * (σ - τ N) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N => intervalMarginalError (m N) (ρ N) v T) atTop (𝓝 0) := by
  refine tendsto_of_weighted_KL (h.weighted hτ hm hi hdiff) ?_
  filter_upwards [eventually_gt_atTop 0, he, hp] with N hn he' hp' using h.marginal hn he' hp'

theorem entropy_tendsto (hτ : Tendsto τ atTop (𝓝 σ))
    (hi : Tendsto (fun N => particleKL (torusVolume d) (p N) (r 0)) atTop (𝓝 0)) :
    Tendsto (fun N => intervalKL (ρ N) v T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N => (particleKL (torusVolume d) (p N) (r 0)).toReal)
      atTop (𝓝 0) := by simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hi
  have h2 := ((tendsto_const_nhds (x := σ)).sub hτ).pow 2
  simpa using h.weighted (m := fun _ => 1) hτ (by simpa using tendsto_one_div_atTop_nhds_zero_nat)
    (by simpa using h1) (by simpa using h2)

theorem chaos (hτ : Tendsto τ atTop (𝓝 σ))
    (hi : Tendsto (fun N => particleKL (torusVolume d) (p N) (r 0)) atTop (𝓝 0))
    (he : ∀ᶠ N in atTop, ExchangeableDensity (torusVolume d) (p N)) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N => intervalMarginalError k (ρ N) v T) atTop (𝓝 0) := by
  have hu := ENNReal.Tendsto.const_mul (a := k) (h.entropy_tendsto hτ hi)
    (Or.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at hu
  refine tendsto_of_weighted_KL (m := fun _ => k) hu ?_
  filter_upwards [eventually_gt_atTop 0, he] with N hn he' using h.marginal hn he' hk

end InitialFamily

end JabinWang
