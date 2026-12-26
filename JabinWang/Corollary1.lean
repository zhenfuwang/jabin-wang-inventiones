import JabinWang.StrongChaos

/-!
# Corollary 1 from the two equations and Definition 2

The entropy estimate applies to arbitrary particle laws. For the
conclusion on individual marginals we state the symmetry assumption
needed for equation (12). It is enough for the joint law to be
exchangeable at almost every time.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ c H S : ℝ} {τ : ℕ → ℝ}

/-- Uniform convergence of the relative entropy per particle and strong
propagation of chaos at every fixed marginal order. -/
theorem corollary1
    (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → σ ≤ τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    Tendsto (fun N => essentialKL (ρ N) r t) atTop (𝓝 0) ∧
    ((∀ N, 0 < N → ExchangeableOn (ρ N) t) →
      ∀ k, 0 < k → Tendsto (fun N => essentialMarginalError k (ρ N) r t) atTop (𝓝 0)) := by
  obtain ⟨_, h⟩ := theorem1_uniform ht hσ hc e hk hd hF hr heq
  obtain ⟨_, hq⟩ := h.family hτ hsol
  have hu := (hq.tendsto hσ hlim h0).2
  exact ⟨hu, fun he _ hpos => hq.marginal_tendsto hpos he hu⟩

/-- The explicit rate (13). The constant does not depend on the particle
count or on the choice of observed labels. -/
theorem corollary1_rate
    (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → σ ≤ τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t)
    (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : ∀ N, 0 < N → |σ - τ N| ≤ S / N) :
    let D := if S = 0 then 0 else divergenceSize f
    let M := FirstOrder.uniformCoefficient d σ H D c (FirstOrder.size r t)
    let C := entropyRateConstant H S M (kernelNorm κ) t
    ∀ N, 0 < N → essentialKL (ρ N) r t ≤ ENNReal.ofReal (C / N) ∧
      (ExchangeableOn (ρ N) t → ∀ k, 0 < k → essentialMarginalError k (ρ N) r t ≤
        ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N)) := by
  intro D M C
  obtain ⟨_, h⟩ := theorem1_uniform ht hσ hc e hk hd hF hr heq
  obtain ⟨_, hq⟩ := h.family hτ hsol
  have hD (N) (hn : 0 < N) : divergenceCost σ (τ N) (divergenceSize f) ≤ D := by
    unfold D
    split
    · rename_i hz
      have he := hdiff N hn
      rw [hz, zero_div, abs_nonpos_iff, sub_eq_zero] at he
      rw [← he, divergenceCost_same]
    · exact FirstOrder.divergenceCost_le f _ _
  have hd0 : 0 ≤ D := (divergenceCost_nonneg ENNReal.toReal_nonneg).trans (hD 1 one_pos)
  have hC : 0 ≤ C := entropyRateConstant_nonneg ht.le hH hS
    (FirstOrder.uniformCoefficient_nonneg hσ hH hd0)
  intro N hn
  obtain ⟨ha, hb⟩ := hq.rate ht.le hσ hH h0 hdiff hD N hn
  exact ⟨ha.trans hb, fun he _ hk' => hq.marginal_rate hk' hn he hC (ha.trans hb)⟩

end JabinWang
