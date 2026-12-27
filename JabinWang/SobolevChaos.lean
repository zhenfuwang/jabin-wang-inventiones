import JabinWang.Theorem1MarginalFisher
import JabinWang.FisherChaos

/-!
# Propagation of chaos for spatial weak derivatives

Under the convergence hypotheses of Corollary 1 the time integral
of the W¹,¹ error tends to zero at every fixed order. Relative Fisher
information per observed particle tends to zero uniformly even when
the order and the selected labels vary freely with N.
-/

namespace JabinWang
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ c : ℝ} {τ : ℕ → ℝ} {e : Fin d → E}

theorem tendsto_marginal_derivative {m : ℕ → ℕ}
    (ha : ∀ᶠ N in atTop, MarginalGradientEstimates (ρ N) (w N) e r t c)
    (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hI : Tendsto (fun N => fisherIntegral (ρ N) (w N) e r t) atTop (𝓝 0))
    (hB : Tendsto (fun N => essentialMarginalError (m N) (ρ N) r t) atTop (𝓝 0)) :
    Tendsto (fun N => marginalDerivativeError (m N) (w N) e r t) atTop (𝓝 0) := by
  let B := fun N => (essentialMarginalError (m N) (ρ N) r t).toReal
  have hb : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB
  have hu := ENNReal.tendsto_ofReal ((hI.sqrt.const_mul (√t)).add
    ((hb.const_mul t).mul_const (d * (FirstOrder.size r t / c))))
  simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero, ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [ha, eventually_gt_atTop 0, hB.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with N he hn hf
  exact he.derivative (hex N hn) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hf.ne).ge le_rfl

theorem tendsto_marginal_sobolev {k : ℕ}
    (ha : ∀ᶠ N in atTop, MarginalGradientEstimates (ρ N) (w N) e r t c)
    (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hI : Tendsto (fun N => fisherIntegral (ρ N) (w N) e r t) atTop (𝓝 0))
    (hB : Tendsto (fun N => essentialMarginalError k (ρ N) r t) atTop (𝓝 0)) :
    Tendsto (fun N => marginalSobolevError k (ρ N) (w N) e r t) atTop (𝓝 0) := by
  let B := fun N => (essentialMarginalError k (ρ N) r t).toReal
  have hb : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB
  have hu := ENNReal.tendsto_ofReal ((hb.const_mul t).add (((hI.sqrt.const_mul (√t)).add
    ((hb.const_mul t).mul_const (d * (FirstOrder.size r t / c)))).const_mul (k : ℝ)))
  simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero, ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [ha, eventually_gt_atTop 0, hB.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with N he hn hf
  exact he.sobolev (hex N hn) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hf.ne).ge le_rfl

variable (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
  (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
  (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
  (hsol : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e F f κ (τ N) t)
  (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
  (hlim : Tendsto τ atTop (𝓝 σ))
  (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0))

include ht hσ hc hk hd hF hr heq hsol hex hlim h0 in
theorem corollary1_sobolev :
    (∀ k, 0 < k → Tendsto (fun N => marginalSobolevError k (ρ N) (w N) e r t) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k, 0 < k → ∀ a : Fin k ↪ Fin N, ∀ s ∈ Icc 0 t,
      fisherIntegral (marginalFlow (torusVolume d) a (ρ N))
        (marginalGradient (torusVolume d) a (w N)) e r s < ε) := by
  have hp := referenceExponent_mem d
  have hI := corollary1_fisher ht hc e hk hd hF hr hp heq hsol hσ hlim h0
  have hB := (corollary1_quadratic ht hσ hc e hk hd hF hr heq
    (fun N hn => ⟨w N, hsol N hn⟩) hlim h0).2 hex
  have ha : ∀ᶠ N in atTop, MarginalGradientEstimates (ρ N) (w N) e r t c := by
    filter_upwards [eventually_gt_atTop 0, hlim.eventually (lt_mem_nhds hσ),
      h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with N hn hτ hi
    exact theorem1_marginal_fisher hn ht hτ hc e hk hd hF hr hp heq (hsol N hn) hi.ne
  refine ⟨fun k hpos => tendsto_marginal_sobolev ha hex
    (hI.tendsto_at (right_mem_Icc.mpr ht.le)) (hB k hpos), fun ε hε => ?_⟩
  filter_upwards [ha, eventually_gt_atTop 0, Metric.tendstoUniformlyOn_iff.mp hI ε hε]
    with N he hn hu
  intro k hk' a s hs
  have hb := hu s hs
  rw [dist_zero_left, Real.norm_of_nonneg (fisherIntegral_nonneg _ _ _ _ _)] at hb
  exact (he.information (hex N hn) hk' a s hs).trans_lt hb

end JabinWang
