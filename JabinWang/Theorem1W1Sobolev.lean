import JabinWang.Theorem1W1Chaos
import JabinWang.Theorem1W1MarginalFisher
import JabinWang.SobolevChaos
import JabinWang.Theorem1W1Information

/-!
# Uniform relative information and strong Sobolev convergence
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}
  {B C θ H S : ℝ} {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

open Inviscid

variable (ht : 0 < t) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
  (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
  (hr : W1Reference r t c B C) (heq : CompactFluxEquation κ F r e σ t)
  (hsol : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e F f κ (ν N) t)

include ht hc hk hd hF hr heq hsol

theorem corollary1_w1_fisher (hσ : 0 < σ) (hlim : Tendsto ν atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun N => fisherIntegral (ρ N) (w N) e r) (fun _ => 0) atTop (Icc 0 t) := by
  let G := FirstOrder.size r t
  let A := FirstOrder.quadraticGrowth κ (σ / 2 / 2) c G
  have hb := tendsto_quadratic_bound h0 hσ hlim A (d * (G / c)) t
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hpos : 0 < σ / 2 / 4 * ε := by positivity
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (lt_mem_nhds (half_lt_self hσ)),
    h0.eventually (gt_mem_nhds ENNReal.zero_lt_top),
    hb.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hpos))] with N hn hτ hi he
  intro s hs
  have hu := theorem1_w1_information_uniform hn ht hc e hk hd hF hr heq (hsol N hn)
    (half_pos hσ) hτ.le hi.ne hs
  have hl := (ENNReal.ofReal_le_ofReal hu).trans_lt he
  rw [dist_zero_left, Real.norm_of_nonneg (fisherIntegral_nonneg _ _ _ _ _)]
  exact lt_of_mul_lt_mul_left ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hl) (by positivity)

theorem corollary1_w1_sobolev (hσ : 0 < σ)
    (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hlim : Tendsto ν atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    (∀ k, 0 < k → Tendsto (fun N => marginalSobolevError k (ρ N) (w N) e r t) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k, 0 < k → ∀ a : Fin k ↪ Fin N, ∀ s ∈ Icc 0 t,
      fisherIntegral (marginalFlow (torusVolume d) a (ρ N))
        (marginalGradient (torusVolume d) a (w N)) e r s < ε) := by
  have hI := corollary1_w1_fisher ht hc e hk hd hF hr heq hsol hσ hlim h0
  have hB := (corollary1_w1 ht hσ hc e hk hd hF hr heq
    (fun N hn => ⟨w N, hsol N hn⟩) hlim h0).2 hex
  have ha : ∀ᶠ N in atTop, MarginalGradientEstimates (ρ N) (w N) e r t c := by
    filter_upwards [eventually_gt_atTop 0, hlim.eventually (lt_mem_nhds hσ),
      h0.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with N hn hτ hi
    exact theorem1_w1_marginal_fisher hn ht hτ hc e hk hd hF hr heq (hsol N hn) hi.ne
  refine ⟨fun k hpos => tendsto_marginal_sobolev ha hex
    (hI.tendsto_at (right_mem_Icc.mpr ht.le)) (hB k hpos), fun ε hε => ?_⟩
  filter_upwards [ha, eventually_gt_atTop 0, Metric.tendstoUniformlyOn_iff.mp hI ε hε]
    with N he hn hu
  intro k hk' a s hs
  have hb := hu s hs
  rw [dist_zero_left, Real.norm_of_nonneg (fisherIntegral_nonneg _ _ _ _ _)] at hb
  exact (he.information (hex N hn) hk' a s hs).trans_lt hb

end JabinWang
