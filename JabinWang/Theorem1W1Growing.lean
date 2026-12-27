import JabinWang.Theorem1W1SobolevRate
import JabinWang.GrowingSobolev

/-!
# First-order chaos in growing dimensions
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

open Real

variable {m : ℕ → ℕ}

theorem corollary1_w1_sobolev_growing (ht : 0 < t) (hθ : 0 < θ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r t c B C) (heq : CompactFluxEquation κ F r e σ t)
    (hτ : ∀ N, 0 < N → θ ≤ ν N)
    (hsol : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e F f κ (ν N) t)
    (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : ∀ N, 0 < N → (σ - ν N) ^ 2 ≤ S / N)
    (hex : ∀ N, 0 < N → ExchangeableOn (ρ N) t)
    (hp : ∀ᶠ N in atTop, 0 < m N) :
    (Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
      Tendsto (fun N => marginalDerivativeError (m N) (w N) e r t) atTop (𝓝 0)) ∧
    (Tendsto (fun N => (m N : ℝ) ^ 2 / N) atTop (𝓝 0) →
      Tendsto (fun N => euclideanSobolevError (m N) (ρ N) (w N) e r t) atTop (𝓝 0)) ∧
    (Tendsto (fun N => (m N : ℝ) ^ 3 / N) atTop (𝓝 0) →
      Tendsto (fun N => marginalSobolevError (m N) (ρ N) (w N) e r t) atTop (𝓝 0)) := by
  have hb (N) (hn : 0 < N) (hm : 0 < m N) :=
    corollary1_w1_sobolev_rate hn ht hc e hk hd hF hr heq (hsol N hn) hθ (hτ N hn)
      hH hS (h0 N hn) (hdiff N hn) (hex N hn) hm
  let G := FirstOrder.size r t
  let R := d * (G / c)
  let L := quadraticRateConstant H S (FirstOrder.quadraticGrowth κ θ c G) R θ t
  let D := 4 * fisherRateConstant r κ t c θ H S / θ
  refine ⟨tendsto_of_derivative_rate (t := t) (C := L) (D := D) (L := R) ?_ hp,
    tendsto_of_uniform_sobolev_rate (B := t * √(2*L) + √t * √D + t * √(2*L) * R) ?_,
    tendsto_of_sobolev_rate (t := t) (C := L) (D := D) (L := R) ?_ hp⟩
  · filter_upwards [eventually_gt_atTop 0, hp] with N hn hm using (hb N hn hm).2.1
  · filter_upwards [eventually_gt_atTop 0, hp] with N hn hm using (hb N hn hm).2.2.2
  · filter_upwards [eventually_gt_atTop 0, hp] with N hn hm using (hb N hn hm).2.2.1

end JabinWang
