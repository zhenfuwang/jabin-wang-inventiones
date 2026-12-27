import JabinWang.Theorem1W1MarginalFisher
import JabinWang.EuclideanSobolevRate

/-!
# Rates for weak derivatives with three choices of marginal norm
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p : ℝ × Cell d → ℝ} {B' C : ℝ}

open FirstOrder
open RoughReference

variable {T : ℝ}

open Real

theorem corollary1_w1_sobolev_rate (hN : 0 < N) (hT : 0 < T) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : CompactEntropySolution ρ w e F f κ τ T)
    {H S : ℝ} (hθ : 0 < θ) (hle : θ ≤ τ) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : (σ - τ) ^ 2 ≤ S / N)
    (hex : ExchangeableOn ρ T) {k : ℕ} (hk' : 0 < k) :
    let G := FirstOrder.size r T
    let A := FirstOrder.quadraticGrowth κ θ c G
    let L := quadraticRateConstant H S A (d * (G / c)) θ T
    let R := d * (G / c)
    let D := 4 * fisherRateConstant r κ T c θ H S / θ
    (∀ a : Fin k ↪ Fin N, ∀ s ∈ Icc 0 T,
      fisherIntegral (marginalFlow (torusVolume d) a ρ)
        (marginalGradient (torusVolume d) a w) e r s ≤ D / N) ∧
    marginalDerivativeError k w e r T ≤
      ENNReal.ofReal ((√T * √D + T * √(2 * k * L) * R) / √N) ∧
    marginalSobolevError k ρ w e r T ≤
      ENNReal.ofReal ((T * √(2 * k * L) + k * (√T * √D + T * √(2 * k * L) * R)) / √N) ∧
    euclideanSobolevError k ρ w e r T ≤
      ENNReal.ofReal ((T * √(2*L) + √T * √D + T * √(2*L) * R) * (k / √N)) := by
  intro G A L R D
  obtain ⟨v, hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  obtain ⟨q, _, hq, _, _, he, _⟩ := hv.estimate hN (hθ.trans_le hle) ⟨w, hsol⟩
  have hL : 0 ≤ L := quadraticRateConstant_nonneg hH hS
    (FirstOrder.quadraticGrowth_nonneg _ hθ _ _) hθ hT.le
  have hu := (essentialKL_le_intervalKL hv.toReferenceVersion hq).trans
    (he.rate hN hT.le hθ hle hH h0 hdiff)
  have hb := (essentialMarginalError_bound hk' hsol.toProbabilityData
    hv.toReferenceVersion hex).trans
    ((ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hu (by positivity))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (marginalError_rate_constant k N hL))
  have hi (s : ℝ) := theorem1_w1_information_rate (s := s) hN hT hc e hk hd hF hr heq
    hsol hθ hle hH h0 hdiff
  have ha := theorem1_w1_marginal_fisher hN hT (hθ.trans_le hle) hc e hk hd hF hr heq hsol
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0)
  have hi' : fisherIntegral ρ w e r T ≤ D / N := hi (s := T) (right_mem_Icc.mpr hT.le)
  change essentialMarginalError k ρ r T ≤ ENNReal.ofReal (√(2 * k * L) / √N) at hb
  refine ⟨fun a s hs => (ha.information hex hk' a s hs).trans (hi (s := s) hs),
    (ha.derivative hex (by positivity) hb hi').trans_eq ?_,
    (ha.sobolev hex (by positivity) hb hi').trans_eq ?_,
    ha.joint.euclidean_sobolev_rate e hex hc hT.le hr.score hv.toReferenceVersion hk' hb hi'⟩ <;>
    rw [Real.sqrt_div' _ (Nat.cast_nonneg N)] <;> congr 1 <;> dsimp [R, G] <;> ring

end JabinWang
