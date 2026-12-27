import JabinWang.SelectedFamily

/-!
# Corollary 1 up to both endpoints

All suprema in this file are genuine time suprema for the same
representatives. Initial entropy may be infinite at finitely many
indices in the convergence theorem.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ c θ H S C : ℝ} {τ : ℕ → ℝ}

namespace SelectedFamily

theorem tendsto {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : SelectedFamily ρ q r v e F f κ t σ c τ Regular)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    Tendsto (fun N => intervalKL (q N) v t) atTop (𝓝 0) ∧
    ((∀ N, 0 < N → ExchangeableOn (ρ N) t) →
      ∀ k, 0 < k → Tendsto (fun N => intervalMarginalError k (q N) v t) atTop (𝓝 0)) := by
  let G := FirstOrder.size r t
  let A := FirstOrder.quadraticGrowth κ (σ / 2) c G
  have hb := tendsto_quadratic_bound h0 h.diffusion hlim A (d * (G / c)) t
  have hfin := h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hu : Tendsto (fun N => intervalKL (q N) v t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0, hlim.eventually (lt_mem_nhds (half_lt_self h.diffusion)),
      hfin] with N hn hτ hi
    exact (h.law N hn).quadratic.intervalKL_le hn (half_pos h.diffusion) hτ.le hi.ne
  refine ⟨hu, fun he k hk => ?_⟩
  have hm := ENNReal.Tendsto.const_mul (a := 2 * k) hu
    (Or.inr (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))
  have hs := hm.ennrpow_const (1 / 2 : ℝ)
  rw [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_gt_atTop 0, hfin] with N hn hi
  exact h.marginal_bound hn hi.ne (he N hn) hk

/-- Apply any inverse particle count entropy estimate to varying orders. -/
theorem growing {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : SelectedFamily ρ q r v e F f κ t σ c τ Regular)
    (he : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hfin : ∀ᶠ N in atTop, particleKL (torusVolume d) (ρ N 0) (r 0) ≠ ∞)
    (hC : 0 ≤ C) (hu : ∀ᶠ N in atTop, intervalKL (q N) v t ≤ ENNReal.ofReal (C / N))
    {m : ℕ → ℕ} (hp : ∀ᶠ N in atTop, 0 < m N)
    (hm : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N => intervalMarginalError (m N) (q N) v t) atTop (𝓝 0) := by
  refine tendsto_of_marginal_rate (C := C) ?_ hm
  filter_upwards [eventually_gt_atTop 0, hp, hfin, hu] with N hn hpos hi hb
  exact h.marginal_rate hn hi (he N hn) hC hb (m N) hpos

theorem quadratic_rate {Regular : (ℝ → Cell d → ℝ) → Prop}
    (h : SelectedFamily ρ q r v e F f κ t σ c τ Regular)
    (hθ : 0 < θ) (hτ : ∀ N, 0 < N → θ ≤ τ N)
    (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : ∀ N, 0 < N → (σ - τ N) ^ 2 ≤ S / N) :
    let G := FirstOrder.size r t
    let A := FirstOrder.quadraticGrowth κ θ c G
    let C := quadraticRateConstant H S A (d * (G / c)) θ t
    ∀ N, 0 < N → intervalKL (q N) v t ≤ ENNReal.ofReal (C / N) ∧
      (ExchangeableOn (ρ N) t → ∀ k, 0 < k → intervalMarginalError k (q N) v t ≤
        ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N)) := by
  intro G A C N hn
  have hC : 0 ≤ C := quadraticRateConstant_nonneg hH hS
    (FirstOrder.quadraticGrowth_nonneg _ hθ _ _) hθ h.time.le
  have hu := (h.law N hn).quadratic.rate hn h.time.le hθ (hτ N hn) hH (h0 N hn) (hdiff N hn)
  exact ⟨hu, fun he =>
    h.marginal_rate hn (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h0 N hn)) he hC hu⟩

end SelectedFamily

/-- The entropy bound and strong chaos for the closed-interval representatives.
The particle diffusivities may approach their positive limit from either side. -/
theorem corollary1_closed
    (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    ∃ v q, SelectedFamily ρ q r v e F f κ t σ c τ ∧
    Tendsto (fun N => intervalKL (q N) v t) atTop (𝓝 0) ∧
    ((∀ N, 0 < N → ExchangeableOn (ρ N) t) →
      ∀ k, 0 < k → Tendsto (fun N => intervalMarginalError k (q N) v t) atTop (𝓝 0)) := by
  obtain ⟨v, q, h⟩ := theorem1_family ht hσ hc e hk hd hF hr heq hτ hsol
  exact ⟨v, q, h, h.tendsto hlim h0⟩

/-- Equation (13) with the same explicit constant as for the original flow. -/
theorem corollary1_closed_rate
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
    ∃ v q, SelectedFamily ρ q r v e F f κ t σ c τ ∧
      ∀ N, 0 < N → intervalKL (q N) v t ≤ ENNReal.ofReal (C / N) ∧
        (ExchangeableOn (ρ N) t → ∀ k, 0 < k → intervalMarginalError k (q N) v t ≤
          ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N)) := by
  intro D M C
  obtain ⟨v, q, h⟩ := theorem1_family ht hσ hc e hk hd hF hr heq
    (fun N hn => hσ.trans_le (hτ N hn)) hsol
  refine ⟨v, q, h, fun N hn => ?_⟩
  obtain ⟨hkl, herr⟩ := h.suprema hn (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h0 N hn))
  simp_rw [hkl, herr]
  exact corollary1_rate ht hσ hc e hk hd hF hr heq hτ hsol hH hS h0 hdiff N hn

end JabinWang
