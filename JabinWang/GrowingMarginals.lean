import JabinWang.Corollary1
import JabinWang.QuadraticChaos

/-!
# Corollary 1 for a growing number of observed particles

The constant from the entropy estimate is independent of the
marginal order. As a result, k = o(N) suffices for L¹ convergence
uniformly in time and over all selections of k labels.
-/

namespace JabinWang
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ θ c H S : ℝ} {τ : ℕ → ℝ} {m : ℕ → ℕ}

theorem tendsto_of_marginal_rate {L : ℕ → ℝ≥0∞} {C : ℝ}
    (hb : ∀ᶠ N in atTop, L N ≤ ENNReal.ofReal (√(2 * m N * C) / √N))
    (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto L atTop (𝓝 0) := by
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hm.const_mul 2).mul_const C).sqrt
  have he (N : ℕ) : √(2 * m N * C) / √N = √(2 * ((m N : ℝ) / N) * C) := by
    rw [← Real.sqrt_div' _ (Nat.cast_nonneg N)]
    congr 1
    ring
  simp only [Function.comp_def, mul_zero, zero_mul, Real.sqrt_zero, ENNReal.ofReal_zero] at ht
  simp_rw [he] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le _) hb

/-- Growing orders under the quadratic diffusivity condition. -/
theorem corollary1_quadratic_growing
    (ht : 0 < t) (hθ : 0 < θ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → θ ≤ τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t)
    (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : ∀ N, 0 < N → (σ - τ N) ^ 2 ≤ S / N)
    (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hp : ∀ᶠ N in atTop, 0 < m N)
    (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N => essentialMarginalError (m N) (ρ N) r t) atTop (𝓝 0) := by
  have hb := corollary1_quadratic_rate ht hθ hc e hk hd hF hr heq hτ hsol hH hS h0 hdiff
  let A := FirstOrder.quadraticGrowth κ θ c (FirstOrder.size r t)
  let C := quadraticRateConstant H S A (d * (FirstOrder.size r t / c)) θ t
  refine tendsto_of_marginal_rate (C := C) ?_ hm
  filter_upwards [eventually_gt_atTop 0, hp] with N hn hpos
  exact (hb N hn).2 (hex N hn) (m N) hpos

/-- The rate hypotheses of Corollary 1 give convergence for every
eventually positive sublinear sequence of marginal orders. -/
theorem corollary1_growing
    (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → σ ≤ τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t)
    (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : ∀ N, 0 < N → |σ - τ N| ≤ S / N)
    (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hp : ∀ᶠ N in atTop, 0 < m N)
    (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N => essentialMarginalError (m N) (ρ N) r t) atTop (𝓝 0) := by
  have hb := corollary1_rate ht hσ hc e hk hd hF hr heq hτ hsol hH hS h0 hdiff
  let D := if S = 0 then 0 else divergenceSize f
  let M := FirstOrder.uniformCoefficient d σ H D c (FirstOrder.size r t)
  refine tendsto_of_marginal_rate (C := entropyRateConstant H S M (kernelNorm κ) t) ?_ hm
  filter_upwards [eventually_gt_atTop 0, hp] with N hn hpos
  exact (hb N hn).2 (hex N hn) (m N) hpos

end JabinWang
