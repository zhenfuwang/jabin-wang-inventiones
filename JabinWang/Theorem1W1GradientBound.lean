import JabinWang.GradientScaling
import JabinWang.Theorem1W1Information
import JabinWang.Theorem1W1MarginalFisher
import JabinWang.EuclideanSobolev

/-!
# A joint entropy and Fisher bound at arbitrary marginal orders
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

/-- A single entropy bound controls all three gradient norms. -/
theorem GradientSlab.sobolev_at_scale (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e T) (hT : 0 ≤ T) (hc : 0 < c) (hs : ScoreSlab r T c M)
    (hv : ReferenceVersion r v T c) {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hu : essentialKL ρ r T ≤ ENNReal.ofReal H) (hi : fisherIntegral ρ w e r T ≤ D * H)
    (hex : ExchangeableOn ρ T) {k : ℕ} (hk' : 0 < k) :
    let A := gradientFactor T D (d * (M / c))
    marginalDerivativeError k w e r T ≤ ENNReal.ofReal (A * √((k : ℝ)^1 * H)) ∧
    euclideanSobolevError k ρ w e r T ≤ ENNReal.ofReal (A * √((k : ℝ)^2 * H)) ∧
    marginalSobolevError k ρ w e r T ≤ ENNReal.ofReal (A * √((k : ℝ)^3 * H)) := by
  have hb : essentialMarginalError k ρ r T ≤ ENNReal.ofReal (√(2 * k * H)) := by
    refine (essentialMarginalError_bound hk' h.probability hv hex).trans ?_
    refine (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hu (by positivity))
      (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq ?_
    simpa using marginalError_rate_constant k 1 hH
  obtain ⟨ha,hb',hc'⟩ := gradient_scaling (L := d * (M / c)) hT hD hH hk'
  exact ⟨(h.marginalDerivativeError_le_of_score e hex hc hT hs hv
      (Real.sqrt_nonneg _) hb hi).trans (ENNReal.ofReal_le_ofReal ha),
    (h.euclidean_sobolev e hex hc hT hs hv hk' (Real.sqrt_nonneg _) hb hi).trans
      (ENNReal.ofReal_le_ofReal hb'),
    (h.marginalSobolevError_le_of_score e hex hc hT hs hv (Real.sqrt_nonneg _) hb hi).trans
      (ENNReal.ofReal_le_ofReal hc')⟩

/-- The scale on the right keeps the true initial relative entropy and
the squared discrepancy of the two diffusion constants. -/
theorem theorem1_w1_gradient_bound (hN : 0 < N) (hT : 0 < T) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : CompactEntropySolution ρ w e F f κ τ T)
    (hθ : 0 < θ) (hle : θ ≤ τ) (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞)
    (hex : ExchangeableOn ρ T) {k : ℕ} (hk' : 0 < k) :
    let G := FirstOrder.size r T
    let L := d * (G / c)
    let A := gradientFactor T (4/θ) L
    let H := shiftedUpper N (particleKL (torusVolume d) (ρ 0) (r 0)).toReal
      (FirstOrder.quadraticGrowth κ (θ/2) c G) (viscosityRate σ τ L) T
    0 ≤ H ∧
    marginalDerivativeError k w e r T ≤ ENNReal.ofReal (A * √((k : ℝ)^1 * H)) ∧
    euclideanSobolevError k ρ w e r T ≤ ENNReal.ofReal (A * √((k : ℝ)^2 * H)) ∧
    marginalSobolevError k ρ w e r T ≤ ENNReal.ofReal (A * √((k : ℝ)^3 * H)) := by
  intro G L A H
  have hτ := hθ.trans_le hle
  obtain ⟨v, hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  obtain ⟨q, _, hq, _, _, he, _⟩ := hv.estimate hN hτ ⟨w,hsol⟩
  have hu : essentialKL ρ r T ≤ ENNReal.ofReal H :=
    (essentialKL_le_intervalKL hv.toReferenceVersion hq).trans
      (he.intervalKL_le hN (half_pos hθ) ((half_le_self hθ.le).trans hle) h0)
  have hI : θ / 4 * fisherIntegral ρ w e r T ≤ H :=
    theorem1_w1_information_uniform hN hT hc e hk hd hF hr heq hsol hθ hle h0
      (right_mem_Icc.mpr hT.le)
  have hH := (mul_nonneg (by positivity) (fisherIntegral_nonneg _ _ _ _ _)).trans hI
  have hi : fisherIntegral ρ w e r T ≤ 4/θ * H := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    linarith only [hI]
  have hf := (hv.initial_kl hT.le hN hsol.toProbabilityData).1.mp h0
  have h := hsol.gradientSlab hT hτ e hk hd hF hf
  exact ⟨hH, h.sobolev_at_scale e hT.le hc hr.score hv.toReferenceVersion
    (by positivity : 0 ≤ 4/θ) hH hu hi hex hk'⟩

end JabinWang
