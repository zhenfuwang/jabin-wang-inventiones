import JabinWang.QuadraticRate
import JabinWang.StrongChaos

/-!
# Strong propagation of chaos under two-sided viscosity convergence

The diffusion coefficients can approach the positive limit from
either side. For the rate in (13) it suffices that the square of
the diffusivity error be O(1/N).
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t θ σ c H S : ℝ} {τ : ℕ → ℝ}

theorem tendsto_quadratic_bound {h : ℕ → ℝ≥0∞} (hh : Tendsto h atTop (𝓝 0))
    (hσ : 0 < σ) (hτ : Tendsto τ atTop (𝓝 σ)) (A L t : ℝ) :
    Tendsto (fun N => ENNReal.ofReal (shiftedUpper N (h N).toReal A
      (viscosityRate σ (τ N) L) t)) atTop (𝓝 0) := by
  have hi : Tendsto (fun N => (h N).toReal) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh
  have hb : Tendsto (fun N => viscosityRate σ (τ N) L) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := σ)).sub hτ).pow 2).div
      (hτ.const_mul 2) (by positivity : 2 * σ ≠ 0)
    simpa [viscosityRate] using h.mul_const (L ^ 2)
  have hn : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  simpa [shiftedUpper] using ENNReal.tendsto_ofReal
    ((((hi.add hn).add (hb.mul_const t)).const_mul (Real.exp (A * t))).sub hn)

/-- There is no ordering hypothesis on the diffusivities. Positivity
of the limit gives an eventual common lower bound. -/
theorem corollary1_quadratic
    (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    Tendsto (fun N => essentialKL (ρ N) r t) atTop (𝓝 0) ∧
    ((∀ N, 0 < N → ExchangeableOn (ρ N) t) →
      ∀ k, 0 < k → Tendsto (fun N => essentialMarginalError k (ρ N) r t) atTop (𝓝 0)) := by
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e hk hd hF hr (referenceExponent_mem d) heq
  let G := FirstOrder.size r t
  let A := FirstOrder.quadraticGrowth κ (σ / 2) c G
  have hb := tendsto_quadratic_bound h0 hσ hlim A (d * (G / c)) t
  have hu : Tendsto (fun N => essentialKL (ρ N) r t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0, hlim.eventually (lt_mem_nhds (half_lt_self hσ)),
      h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with N hn hτ hi
    obtain ⟨q, _, hq, _, _, he, _⟩ := hv.estimate hn ((half_pos hσ).trans hτ) (hsol N hn)
    exact (essentialKL_le_intervalKL hv.toReferenceVersion hq).trans
      (he.intervalKL_le hn (half_pos hσ) hτ.le hi.ne)
  refine ⟨hu, fun he k hpos => ?_⟩
  have h := ENNReal.Tendsto.const_mul (a := 2 * k) hu
    (Or.inr (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)))
  have hs := h.ennrpow_const (1 / 2 : ℝ)
  rw [mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  obtain ⟨_, hw⟩ := hsol N hn
  exact essentialMarginalError_bound hpos hw.toProbabilityData hv.toReferenceVersion (he N hn)

/-- The inverse particle count rate for entropy and inverse square root
rate for every fixed marginal under the weaker diffusivity assumption. -/
theorem corollary1_quadratic_rate
    (ht : 0 < t) (hθ : 0 < θ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → θ ≤ τ N)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (τ N) t)
    (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : ∀ N, 0 < N → (σ - τ N) ^ 2 ≤ S / N) :
    let G := FirstOrder.size r t
    let A := FirstOrder.quadraticGrowth κ θ c G
    let C := quadraticRateConstant H S A (d * (G / c)) θ t
    ∀ N, 0 < N → essentialKL (ρ N) r t ≤ ENNReal.ofReal (C / N) ∧
      (ExchangeableOn (ρ N) t → ∀ k, 0 < k → essentialMarginalError k (ρ N) r t ≤
        ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N)) := by
  intro G A C
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e hk hd hF hr (referenceExponent_mem d) heq
  have hC : 0 ≤ C := quadraticRateConstant_nonneg hH hS
    (FirstOrder.quadraticGrowth_nonneg _ hθ _ _) hθ ht.le
  intro N hn
  obtain ⟨q, w, hq, hw, _, he, _⟩ := hv.estimate hn (hθ.trans_le (hτ N hn)) (hsol N hn)
  have hu := (essentialKL_le_intervalKL hv.toReferenceVersion hq).trans
    (he.rate hn ht.le hθ (hτ N hn) hH (h0 N hn) (hdiff N hn))
  refine ⟨hu, fun hex k hpos => ?_⟩
  exact (essentialMarginalError_bound hpos hw.toProbabilityData hv.toReferenceVersion hex).trans
    ((ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hu (by positivity))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (marginalError_rate_constant k N hC))

end JabinWang
