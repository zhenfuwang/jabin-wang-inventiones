import Checks.SharpDistance
import JabinWang.GrowingMarginals

/-!
# Sharp marginal orders under the hypotheses of Corollary 1

The square-root rate at fixed order is attained in order of magnitude
by independent initial data with a small bias. The same example gives
the exact threshold k = o(N) for a varying number of observed labels.
All diffusivities are identically one.
-/

namespace JabinWang.Checks.SharpHeat
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {t : ℝ} {m : ℕ → ℕ}

theorem necessary (ht : 0 < t) (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N)
    (hv : Tendsto (fun N => essentialMarginalError (m N) (particles t N) (fun _ _ => 1) t)
      atTop (𝓝 0)) : Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) := by
  have hh : Tendsto (fun N => ENNReal.ofReal (√((m N : ℝ) / N) / 8)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hm] with N hN
    exact (essential_distance hN.1 hN.2 ht).1
  have he : Tendsto (fun N => √((m N : ℝ) / N) / 8) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (by positivity : 0 ≤
      √((m _ : ℝ) / (_ : ℕ)) / 8), ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh
  have hh' (N : ℕ) : (√((m N : ℝ) / N) / 8 * 8)^2 = (m N : ℝ) / N := by
    rw [div_mul_cancel₀ _ (by norm_num), Real.sq_sqrt (by positivity)]
  simpa only [hh', zero_mul, zero_pow (by decide : 2 ≠ 0)] using (he.mul_const 8).pow 2

/-- One fixed choice of coefficients and reference witnesses failure
of convergence for every sequence of non-sublinear orders. -/
theorem order_iff (ht : 0 < t) (hm : ∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) :
    Tendsto (fun N => essentialMarginalError (m N) (particles t N) (fun _ _ => 1) t)
      atTop (𝓝 0) ↔ Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) := by
  refine ⟨necessary ht hm, fun h => ?_⟩
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have heq := (lineKernel_theorem1 one_pos ht zero_lt_one).2.1
  exact corollary1_growing (τ := fun _ => 1) (H := 1 / 8) (S := 0)
    ht zero_lt_one zero_lt_one e lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current 1).1 (uniform_reference 2 t) heq (fun _ _ => le_rfl)
    (solution ht) (by norm_num) le_rfl (initial ht.le) (fun _ _ => by simp)
    (fun N _ => exchangeable t N) (hm.mono fun _ hN => hN.1) h

/-- The data of Corollary 1 and matching bounds for every nonempty
selection size. Both the initial entropy and the diffusivity gap
satisfy the original rate assumptions. -/
theorem sharp_rate (ht : 0 < t) :
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let F := shearField singularProfile
    TorusReference r t 1 ∧ CompactFluxEquation lineKernel F r shearBasis 1 t ∧
    BoundedDivergence F 0 shearBasis ∧ NegSobolev lineKernel ∧ NegSobolev (kernelDiv lineKernel) ∧
    ∀ N, 0 < N →
      EntropySolution (particles t N) shearBasis F 0 lineKernel 1 t ∧
      ExchangeableOn (particles t N) t ∧
      particleKL (torusVolume 2) (particles t N 0) (r 0) ≤ ENNReal.ofReal (1 / 8 / N) ∧
      ∀ k, 0 < k → k ≤ N →
        ENNReal.ofReal (√((k : ℝ) / N) / 8) ≤ essentialMarginalError k (particles t N) r t ∧
        essentialMarginalError k (particles t N) r t ≤ ENNReal.ofReal (√((k : ℝ) / N) / 2) :=
  ⟨uniform_reference 2 t, (lineKernel_theorem1 one_pos ht zero_lt_one).2.1,
    (singularShear_current 1).1, lineKernel_mem, lineKernel_solenoidal.div_mem,
    fun N hn => ⟨solution ht N hn, exchangeable t N, initial ht.le N hn,
      fun _ hk hkN => essential_distance hk hkN ht⟩⟩

end JabinWang.Checks.SharpHeat
