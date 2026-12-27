import JabinWang.Theorem1W1Law
import JabinWang.FisherRate
import JabinWang.IntrinsicFisher

/-!
# Quantitative chaos and Fisher information for a bounded weak gradient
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

/-- Corollary 1 with first-order reference data and the quadratic condition
on the diffusivities. The same selected law works for every order of marginal
and for both versions of the estimates. -/
theorem corollary1_w1_rate (hN : 0 < N) (hT : 0 < T) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hσ : 0 < σ)
    (hsol : EntropySolution ρ e F f κ τ T)
    {H S : ℝ} (hθ : 0 < θ) (hle : θ ≤ τ) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : (σ - τ) ^ 2 ≤ S / N) :
    let G := FirstOrder.size r T
    let A := FirstOrder.quadraticGrowth κ θ c G
    let L := quadraticRateConstant H S A (d * (G / c)) θ T
    ∃ v q, ReferenceVersion r v T c ∧ W1Reference v T c B (d*C) ∧
      SpaceTimeFluxEquation κ F v e σ T ∧ SelectedLaw ρ q r v e F f κ T σ τ c ∧
      intervalKL q v T = essentialKL ρ r T ∧
      (∀ k, intervalMarginalError k q v T = essentialMarginalError k ρ r T) ∧
      intervalKL q v T ≤ ENNReal.ofReal (L / N) ∧
      (ExchangeableOn ρ T → ∀ k, 0 < k → intervalMarginalError k q v T ≤
        ENNReal.ofReal (Real.sqrt (2 * k * L) / Real.sqrt N)) := by
  intro G A L
  obtain ⟨v,hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  obtain ⟨q,hq⟩ := hv.law hN hσ (hθ.trans_le hle) hsol
  obtain ⟨hu,hm⟩ := hq.suprema hT hN hv.toReferenceVersion
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0)
  refine ⟨v,q,hv.toReferenceVersion,hv.regularity,hv.equation,hq,hu,hm,?_⟩
  simp_rw [hu,hm]
  exact hq.quadratic_rate hN hT hv.toReferenceVersion hθ hle hH hS h0 hdiff

theorem corollary1_w1_continuous_rate (hN : 0 < N) (hT : 0 < T) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hσ : 0 < σ)
    (hsol : EntropySolution ρ e F f κ τ T)
    {H S : ℝ} (hθ : 0 < θ) (hle : θ ≤ τ) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : (σ - τ) ^ 2 ≤ S / N)
    (hc' : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ))
    (hρ : JointTraceContinuous ρ T) :
    let G := FirstOrder.size r T
    let A := FirstOrder.quadraticGrowth κ θ c G
    let L := quadraticRateConstant H S A (d * (G / c)) θ T
    intervalKL ρ r T ≤ ENNReal.ofReal (L / N) ∧
      (ExchangeableOn ρ T → ∀ k, 0 < k → intervalMarginalError k ρ r T ≤
        ENNReal.ofReal (Real.sqrt (2 * k * L) / Real.sqrt N)) := by
  intro G A L
  obtain ⟨v,q,hv,_,_,hq,hu,hm,hb⟩ :=
    corollary1_w1_rate hN hT hc e hk hd hF hr heq hσ hsol hθ hle hH hS h0 hdiff
  obtain ⟨hu',hm'⟩ := hq.continuous_suprema hN hT hv
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0) hc' hρ
  simp_rw [hu',hm',← hu,← hm]
  exact hb

/-- The information rate applies to any choice of weak derivatives in
Definition 2. It also permits zero reference diffusion. -/
theorem theorem1_w1_information_rate (hN : 0 < N) (hT : 0 < T) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : CompactEntropySolution ρ w e F f κ τ T)
    {H S : ℝ} (hθ : 0 < θ) (hle : θ ≤ τ) (hH : 0 ≤ H)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : (σ - τ) ^ 2 ≤ S / N) (hs : s ∈ Icc 0 T) :
    fisherIntegral ρ w e r s ≤ (4 * fisherRateConstant r κ T c θ H S / θ) / N := by
  have hτ := hθ.trans_le hle
  obtain ⟨v,hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  obtain ⟨q,w',_,hw,_,_,hu⟩ := hv.estimate hN hτ ⟨w,hsol⟩
  have hi := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0
  obtain ⟨hq,_,hb⟩ := hu hi
  have ha := (hv.initial_kl hT.le hN hsol.toProbabilityData).1.mp hi
  rw [hsol.fisher_unique hT hτ e hk hd hF ha hw r hs.2]
  exact (hb.fisher hτ).information_rate hN hT.le hθ hle hw.toProbabilityData
    hv.toReferenceVersion hq hH h0 hdiff hs

end JabinWang
