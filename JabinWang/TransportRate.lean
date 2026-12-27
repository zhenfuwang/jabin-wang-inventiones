import JabinWang.TransportChaos

/-!
# Remark 5 from the hypotheses of Theorem 1

The family of representatives is chosen before all transport exponents
and all marginal orders. The constants for the quantitative estimate
are those of the entropy bound, using the maximum geodesic distance.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ θ c H S C : ℝ} {τ : ℕ → ℝ}

theorem remark5_convergence
    (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t)
    (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    ∃ v q, SelectedFamily ρ q r v e F f κ t σ c τ ∧
      ∀ p : ℝ, 0 < p → ∀ k, 0 < k →
      Tendsto (fun N => intervalTransport p k (q N) v t) atTop (𝓝 0) ∧
      Tendsto (fun N => essentialTransport p k (ρ N) r t) atTop (𝓝 0) := by
  obtain ⟨v, q, h, _, hu⟩ := corollary1_closed ht hσ hc e hk hd hF hr heq hτ hsol hlim h0
  exact ⟨v, q, h, fun _ hp k hpos => h.transport_limit (m := fun _ => k) hp (hu hex k hpos)⟩

/-- An explicit bound on all orders, together with convergence for every sublinear sequence. -/
def TransportRate (ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ) (r v : ℝ → Cell d → ℝ)
    (t C : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p →
    (∀ N, 0 < N → ∀ k, 0 < k →
      intervalTransport p k (q N) v t = essentialTransport p k (ρ N) r t ∧
      intervalTransport p k (q N) v t ≤
        1 / 2 * ENNReal.ofReal (k * C / (2 * N)) ^ (1 / (2 * p))) ∧
    (∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) → Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
      Tendsto (fun N => intervalTransport p (m N) (q N) v t) atTop (𝓝 0) ∧
      Tendsto (fun N => essentialTransport p (m N) (ρ N) r t) atTop (𝓝 0))

theorem SelectedFamily.transportRate {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : SelectedFamily ρ q r v e F f κ t σ c τ Regular)
    (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hf : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞)
    (hu : ∀ N, 0 < N → intervalKL (q N) v t ≤ ENNReal.ofReal (C / N))
    (hm : ∀ N, 0 < N → ∀ k, 0 < k → intervalMarginalError k (q N) v t ≤
      ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N)) :
    TransportRate ρ q r v t C := by
  intro p hp
  refine ⟨fun N hn _ hk => h.transport_rate hn (hf N hn) (hex N hn) hp hk (hu N hn),
    fun m hpos hlim => h.transport_limit hp (tendsto_of_marginal_rate (C := C) ?_ hlim)⟩
  filter_upwards [eventually_gt_atTop 0, hpos] with N hn hk
  exact hm N hn (m N) hk

/-- The N^(-1/(2p)) rate from the original rate assumptions of Corollary 1. -/
theorem remark5_rate
    (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → σ ≤ τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t)
    (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : ∀ N, 0 < N → |σ - τ N| ≤ S / N) :
    let D := if S = 0 then 0 else divergenceSize f
    let M := FirstOrder.uniformCoefficient d σ H D c (FirstOrder.size r t)
    let C := entropyRateConstant H S M (kernelNorm κ) t
    ∃ v q, SelectedFamily ρ q r v e F f κ t σ c τ ∧ TransportRate ρ q r v t C := by
  obtain ⟨v, q, h, hu⟩ := corollary1_closed_rate ht hσ hc e hk hd hF hr heq hτ hsol hH hS h0 hdiff
  exact ⟨v, q, h, h.transportRate hex
    (fun N hn => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h0 N hn))
    (fun N hn => (hu N hn).1) (fun N hn => (hu N hn).2 (hex N hn))⟩

/-- The same conclusion holds with a two-sided quadratic error in diffusivity. -/
theorem remark5_quadratic_rate
    (ht : 0 < t) (hσ : 0 < σ) (hθ : 0 < θ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → θ ≤ τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t)
    (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : ∀ N, 0 < N → (σ - τ N) ^ 2 ≤ S / N) :
    let G := FirstOrder.size r t
    let A := FirstOrder.quadraticGrowth κ θ c G
    let C := quadraticRateConstant H S A (d * (G / c)) θ t
    ∃ v q, SelectedFamily ρ q r v e F f κ t σ c τ ∧ TransportRate ρ q r v t C := by
  obtain ⟨v, q, h⟩ := theorem1_family ht hσ hc e hk hd hF hr heq
    (fun N hn => hθ.trans_le (hτ N hn)) hsol
  have hu := h.quadratic_rate hθ hτ hH hS h0 hdiff
  exact ⟨v, q, h, h.transportRate hex
    (fun N hn => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h0 N hn))
    (fun N hn => (hu N hn).1) (fun N hn => (hu N hn).2 (hex N hn))⟩

end JabinWang
