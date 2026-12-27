import JabinWang.SobolevChaos
import JabinWang.GrowingMarginals

/-!
# Explicit rates for spatial weak derivatives

The two constants come from the quadratic entropy estimate and its
dissipative version. Both are independent of the number of particles,
the order of the marginal, the chosen labels and the gradient witness.
-/

namespace JabinWang
open MeasureTheory Real Set Filter
open scoped ENNReal Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ θ c H S : ℝ} {τ : ℕ → ℝ} {m : ℕ → ℕ}

variable (ht : 0 < t) (hθ : 0 < θ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
  (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
  (hr : TorusReference r t c) (heq : CompactFluxEquation κ F r e σ t)
  (hτ : ∀ N, 0 < N → θ ≤ τ N)
  (hsol : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e F f κ (τ N) t)
  (hH : 0 ≤ H) (hS : 0 ≤ S)
  (h0 : ∀ N, 0 < N → particleKL (torusVolume d) (ρ N 0) (r 0) ≤ ENNReal.ofReal (H / N))
  (hdiff : ∀ N, 0 < N → (σ - τ N) ^ 2 ≤ S / N)

include ht hθ hc hk hd hF hr heq hτ hsol hH hS h0 hdiff

theorem corollary1_sobolev_rate :
    let G := FirstOrder.size r t
    let L := d * (G / c)
    let C := quadraticRateConstant H S (FirstOrder.quadraticGrowth κ θ c G) L θ t
    let D := 4 * fisherRateConstant r κ t c θ H S / θ
    ∀ N, 0 < N → ExchangeableOn (ρ N) t → ∀ k, 0 < k →
      (∀ a : Fin k ↪ Fin N, ∀ s ∈ Icc 0 t,
        fisherIntegral (marginalFlow (torusVolume d) a (ρ N))
          (marginalGradient (torusVolume d) a (w N)) e r s ≤ D / N) ∧
      marginalDerivativeError k (w N) e r t ≤
        ENNReal.ofReal ((√t * √D + t * √(2 * k * C) * L) / √N) ∧
      marginalSobolevError k (ρ N) (w N) e r t ≤
        ENNReal.ofReal ((t * √(2 * k * C) + k * (√t * √D + t * √(2 * k * C) * L)) / √N) := by
  intro G L C D N hn hex k hpos
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (by norm_num)
    (fisherRateConstant_nonneg r κ c ht.le hθ hH hS)) hθ.le
  have hb := (corollary1_quadratic_rate ht hθ hc e hk hd hF hr heq hτ
    (fun n h => ⟨w n, hsol n h⟩) hH hS h0 hdiff N hn).2 hex k hpos
  have hi := corollary1_fisher_rate ht hc e hk hd hF hr (referenceExponent_mem d) heq
    hsol hθ hτ hH h0 hdiff N hn
  have ha := theorem1_marginal_fisher hn ht (hθ.trans_le (hτ N hn)) hc e hk hd hF hr
    (referenceExponent_mem d) heq (hsol N hn) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h0 N hn))
  have hi' : fisherIntegral (ρ N) (w N) e r t ≤ D / N := hi t (right_mem_Icc.mpr ht.le)
  change essentialMarginalError k (ρ N) r t ≤ ENNReal.ofReal (√(2 * k * C) / √N) at hb
  refine ⟨fun a s hs => (ha.information hex hpos a s hs).trans (hi s hs),
    (ha.derivative hex (by positivity) hb hi').trans_eq ?_,
    (ha.sobolev hex (by positivity) hb hi').trans_eq ?_⟩ <;>
    rw [Real.sqrt_div hD] <;> congr 1 <;> dsimp [L, G] <;> ring

end JabinWang
