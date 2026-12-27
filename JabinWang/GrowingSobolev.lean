import JabinWang.SobolevChaosRate

/-!
# Spatial weak derivative estimates at growing marginal orders

Sublinear orders suffice for the largest single particle derivative.
For the sum of all particle derivatives a sufficient condition from the
same estimates is k³/N → 0.
-/

namespace JabinWang
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

variable {t C D L : ℝ} {m : ℕ → ℕ} {B : ℕ → ℝ≥0∞}

private theorem tendsto_power_ratio {j l : ℕ} (hj : j ≤ l)
    (hp : ∀ᶠ N in atTop, 0 < m N)
    (hm : Tendsto (fun N => (m N : ℝ) ^ l / N) atTop (𝓝 0)) :
    Tendsto (fun N => (m N : ℝ) ^ j / N) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [hp] with N hn
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast hn : 1 ≤ (m N : ℝ)) hj) (Nat.cast_nonneg N)

theorem tendsto_of_derivative_rate
    (hb : ∀ᶠ N in atTop, B N ≤
      ENNReal.ofReal ((√t * √D + t * √(2 * m N * C) * L) / √N))
    (hp : ∀ᶠ N in atTop, 0 < m N)
    (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto B atTop (𝓝 0) := by
  have hm' : Tendsto (fun N => (m N : ℝ) ^ 1 / N) atTop (𝓝 0) := by simpa using hm
  have hu := ENNReal.tendsto_ofReal
    (((tendsto_power_ratio (j := 0) (by decide) hp hm').sqrt.const_mul (√t * √D)).add
      ((((hm.const_mul 2).mul_const C).sqrt.const_mul t).mul_const L))
  simp only [pow_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero, ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hb] with N hN
  refine hN.trans_eq ?_
  dsimp
  have he : 2 * ((m N : ℝ) / N) * C = 2 * m N * C / N := by ring
  rw [he, Real.sqrt_div' _ (Nat.cast_nonneg N), Real.sqrt_div' _ (Nat.cast_nonneg N), Real.sqrt_one]
  congr 1
  ring

theorem tendsto_of_sobolev_rate
    (hb : ∀ᶠ N in atTop, B N ≤ ENNReal.ofReal
      ((t * √(2 * m N * C) + m N * (√t * √D + t * √(2 * m N * C) * L)) / √N))
    (hp : ∀ᶠ N in atTop, 0 < m N)
    (hm : Tendsto (fun N => (m N : ℝ) ^ 3 / N) atTop (𝓝 0)) :
    Tendsto B atTop (𝓝 0) := by
  have h₁ := tendsto_power_ratio (j := 1) (by decide) hp hm
  have h₂ := tendsto_power_ratio (j := 2) (by decide) hp hm
  have hu := ENNReal.tendsto_ofReal
    ((((h₁.const_mul 2).mul_const C).sqrt.const_mul t).add
      ((h₂.sqrt.mul_const (√t * √D)).add
        ((((hm.const_mul 2).mul_const C).sqrt.const_mul t).mul_const L)))
  simp only [pow_one, mul_zero, zero_mul, Real.sqrt_zero, add_zero, ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hb] with N hN
  refine hN.trans_eq ?_
  dsimp
  have he : 2 * ((m N : ℝ) / N) * C = 2 * m N * C / N := by ring
  have he' : 2 * ((m N : ℝ) ^ 3 / N) * C = (m N : ℝ) ^ 2 * (2 * m N * C) / N := by ring
  rw [he, he', Real.sqrt_div' _ (Nat.cast_nonneg N), Real.sqrt_div' _ (Nat.cast_nonneg N),
    Real.sqrt_div' _ (Nat.cast_nonneg N), Real.sqrt_mul (sq_nonneg (m N : ℝ)),
    Real.sqrt_sq (Nat.cast_nonneg (m N))]
  congr 1
  ring

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ θ c H S : ℝ} {τ : ℕ → ℝ}

variable (ht : 0 < t) (hθ : 0 < θ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
  (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
  (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
  (hτ : ∀ N, 0 < N → θ ≤ τ N)
  (hsol : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e F f κ (τ N) t)
  (hH : 0 ≤ H) (hS : 0 ≤ S)
  (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
  (hdiff : ∀ N, 0 < N → (σ - τ N) ^ 2 ≤ S / N)

include ht hθ hc hk hd hF hr heq hτ hsol hH hS h0 hdiff

theorem corollary1_sobolev_growing (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hp : ∀ᶠ N in atTop, 0 < m N) :
    (Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
      Tendsto (fun N => marginalDerivativeError (m N) (w N) e r t) atTop (𝓝 0)) ∧
    (Tendsto (fun N => (m N : ℝ) ^ 3 / N) atTop (𝓝 0) →
      Tendsto (fun N => marginalSobolevError (m N) (ρ N) (w N) e r t) atTop (𝓝 0)) := by
  have hb := corollary1_sobolev_rate ht hθ hc e hk hd hF hr heq hτ hsol hH hS h0 hdiff
  let G := FirstOrder.size r t
  let L := d * (G / c)
  let C := quadraticRateConstant H S (FirstOrder.quadraticGrowth κ θ c G) L θ t
  let D := 4 * fisherRateConstant r κ t c θ H S / θ
  refine ⟨tendsto_of_derivative_rate (t := t) (C := C) (D := D) (L := L) ?_ hp,
    tendsto_of_sobolev_rate (t := t) (C := C) (D := D) (L := L) ?_ hp⟩
  · filter_upwards [eventually_gt_atTop 0, hp] with N hn hk'
    exact (hb N hn (hex N hn) _ hk').2.1
  · filter_upwards [eventually_gt_atTop 0, hp] with N hn hk'
    exact (hb N hn (hex N hn) _ hk').2.2

end JabinWang
