import JabinWang.Theorem1W1Uniform
import JabinWang.QuadraticChaos

/-!
# Propagation of chaos for a first-order reference at arbitrary initial rates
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

/-- Only eventual positivity of the particle diffusivity is needed for convergence. -/
theorem corollary1_w1 (ht : 0 < t) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r t c B C) (heq : CompactFluxEquation κ F r e σ t)
    (hsol : ∀ N, 0 < N → EntropySolution (ρ N) e F f κ (ν N) t)
    (hlim : Tendsto ν atTop (𝓝 σ))
    (h0 : Tendsto (fun N => particleKL (torusVolume d) (ρ N 0) (r 0)) atTop (𝓝 0)) :
    Tendsto (fun N => essentialKL (ρ N) r t) atTop (𝓝 0) ∧
    ((∀ N, 0 < N → ExchangeableOn (ρ N) t) →
      ∀ k, 0 < k → Tendsto (fun N => essentialMarginalError k (ρ N) r t) atTop (𝓝 0)) := by
  obtain ⟨v, hv⟩ := theorem1_w1_uniform ht hc e hk hd hF hr heq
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

end JabinWang
