import JabinWang.FisherInput
import JabinWang.QuadraticChaos

/-!
# Dissipation in the propagation of chaos limit

The cumulative relative Fisher information converges to zero uniformly
on the closed interval. With initial entropy and squared diffusivity
error of order 1/N the same rate holds for this integral.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t θ σ c H S : ℝ} {τ : ℕ → ℝ} {P : Set ℝ}

variable (ht : 0 < t) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
  (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
  (hr : TorusReference r t c P) (hp : referenceExponent d ∈ P)
  (heq : CompactFluxEquation κ F r e σ t)
  (hsol : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e F f κ (τ N) t)
include ht hc hk hd hF hr hp heq hsol

theorem corollary1_fisher (hσ : 0 < σ) (hlim : Tendsto τ atTop (𝓝 σ))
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
  have hu := (hsol N hn).information_uniform hn ht hc e hk hd hF hr hp heq (half_pos hσ)
    hτ.le hi.ne hs
  have hl := (ENNReal.ofReal_le_ofReal hu).trans_lt he
  rw [dist_zero_left, Real.norm_of_nonneg (fisherIntegral_nonneg _ _ _ _ _)]
  exact lt_of_mul_lt_mul_left ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hl) (by positivity)

theorem corollary1_fisher_rate (hθ : 0 < θ) (hτ : ∀ N, 0 < N → θ ≤ τ N)
    (hH : 0 ≤ H)
    (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : ∀ N, 0 < N → (σ - τ N) ^ 2 ≤ S / N) :
    let C := 4 * fisherRateConstant r κ t c θ H S / θ
    ∀ N, 0 < N → ∀ s ∈ Icc 0 t, fisherIntegral (ρ N) (w N) e r s ≤ C / N := by
  intro C N hn s hs
  exact (hsol N hn).information_rate hn ht hc e hk hd hF hr hp heq hθ (hτ N hn)
    hH (h0 N hn) (hdiff N hn) hs

end JabinWang
