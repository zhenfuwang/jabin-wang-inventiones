import JabinWang.Theorem1W1Information
import JabinWang.MarginalScale

/-!
# Weighted entropy, Fisher information and marginal laws for growing orders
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

theorem corollary1_w1_weighted_information (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e F f κ (ν N) T)
    {m : ℕ → ℕ} {j : ℕ}
    (hs : MarginalScale m j (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) σ ν) :
    TendstoUniformlyOn (fun N s => (m N : ℝ)^j * fisherIntegral (ρ N) (w N) e r s)
      (fun _ => 0) atTop (Icc 0 T) := by
  let G := FirstOrder.size r T
  let A := FirstOrder.quadraticGrowth κ (σ/2/2) c G
  have hb := hs.upper hσ A (d * (G / c)) T
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hpos : 0 < σ/2/4 * ε := by positivity
  filter_upwards [eventually_gt_atTop 0, hs.finite,
    hs.viscosity.eventually (lt_mem_nhds (half_lt_self hσ)),
    hb.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hpos))] with N hn hi hτ hu
  intro s ht
  have hh := theorem1_w1_information_uniform hn hT hc e hk hd hF hr heq (hsol N hn)
    (half_pos hσ) hτ.le hi ht
  have hh' := mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hh)
    (zero_le ((m N : ℝ≥0∞)^j))
  have hle := hh'.trans_lt hu
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), mul_left_comm] at hle
  rw [dist_zero_left, Real.norm_of_nonneg (mul_nonneg (by positivity)
    (fisherIntegral_nonneg _ _ _ _ _))]
  exact lt_of_mul_lt_mul_left ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hle) (by positivity)

theorem corollary1_w1_weighted (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (ν N) T)
    {m : ℕ → ℕ}
    (hs : MarginalScale m 1 (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) σ ν)
    (hex : ∀ᶠ N in atTop, ExchangeableOn (ρ N) T) :
    Tendsto (fun N => (m N : ℝ≥0∞) * essentialKL (ρ N) r T) atTop (𝓝 0) ∧
    Tendsto (fun N => essentialMarginalError (m N) (ρ N) r T) atTop (𝓝 0) := by
  let G := FirstOrder.size r T
  let A := FirstOrder.quadraticGrowth κ (σ/2) c G
  have hb := hs.upper hσ A (d * (G / c)) T
  simp only [pow_one] at hb
  obtain ⟨v, hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  have hu : Tendsto (fun N => (m N : ℝ≥0∞) * essentialKL (ρ N) r T) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [eventually_gt_atTop 0, hs.finite,
      hs.viscosity.eventually (lt_mem_nhds (half_lt_self hσ))] with N hn hi hτ
    obtain ⟨q, _, hq, _, _, he, _⟩ := hv.estimate hn ((half_pos hσ).trans hτ) (hsol N hn)
    exact mul_le_mul_of_nonneg_left ((essentialKL_le_intervalKL hv.toReferenceVersion hq).trans
      (he.intervalKL_le hn (half_pos hσ) hτ.le hi)) (zero_le _)
  refine ⟨hu, tendsto_of_weighted_KL hu ?_⟩
  filter_upwards [eventually_gt_atTop 0, hex, hs.positive] with N hn he hm
  obtain ⟨_, hw⟩ := hsol N hn
  exact essentialMarginalError_bound hm hw.toProbabilityData hv.toReferenceVersion he

end JabinWang
