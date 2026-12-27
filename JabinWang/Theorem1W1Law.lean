import JabinWang.Theorem1W1Uniform
import JabinWang.Simultaneous
import JabinWang.QuadraticRate

/-!
# One comparison law for entropy and marginals under first-order bounds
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

theorem W1Theorem1.law (h : W1Theorem1 r v e F f κ T σ c B C)
    (hN : 0 < N) (hσ : 0 < σ) (hτ : 0 < τ)
    (hsol : EntropySolution ρ e F f κ τ T) :
    ∃ q, SelectedLaw ρ q r v e F f κ T σ τ c := by
  obtain ⟨q,w,hq,hw,hs,hb,hu⟩ := h.estimate hN hτ hsol
  refine ⟨q,hq,⟨w,hw,hs⟩,hb,fun hle => ?_,fun hi => (hu hi).2.2.shifted τ hτ le_rfl⟩
  by_cases hi : particleKL (torusVolume d) (ρ 0) (r 0) = ∞
  · constructor
    · unfold UniformEstimate
      intro H₀ H D G _ hH
      exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH hi).elim
    · intro s _
      rw [FirstOrder.extendedUpper_infinite hi]
      exact le_top
  exact ((hu hi).2.2.initial hσ).original hle

/-- The actual suprema of continuously prescribed laws coincide with
their essential suprema for entropy and every marginal order. -/
theorem SelectedLaw.continuous_suprema (h : SelectedLaw ρ q r v e F f κ T σ τ c)
    (hN : 0 < N) (hT : 0 < T) (hv : ReferenceVersion r v T c)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞)
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ))
    (hρ : JointTraceContinuous ρ T) :
    intervalKL ρ r T = essentialKL ρ r T ∧
      ∀ k, intervalMarginalError k ρ r T = essentialMarginalError k ρ r T := by
  obtain ⟨he,hm⟩ := h.suprema hT hN hv h0
  have hq (s) (hs : s ∈ Icc 0 T) := (h.traces h0).eq_of_jointConvergence hs
    (p := ρ s) (fun φ hφ => (hρ φ hφ s hs).tendsto.mono_left (traceFilter_le _ _))
  have ha (s) (hs : s ∈ Icc 0 T) : v s =ᵐ[torusVolume d] r s := by
    rw [hv.eq_of_continuous hT hr hv.agree hs]
  constructor
  · rw [← he]
    exact iSup_congr fun s => iSup_congr fun hs => (particleKL_congr (hq s hs) (ha s hs)).symm
  intro k
  rw [← hm k]
  exact iSup_congr fun s => iSup_congr fun hs => (marginalError_congr k (hq s hs) (ha s hs)).symm

/-- A single estimate does not require any regularity of a reference
beyond its version and the law's entropy estimates. -/
theorem SelectedLaw.quadratic_rate (h : SelectedLaw ρ q r v e F f κ T σ τ c)
    (hN : 0 < N) (hT : 0 < T) (hv : ReferenceVersion r v T c)
    {H S : ℝ} (hθ : 0 < θ) (hle : θ ≤ τ) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hdiff : (σ - τ) ^ 2 ≤ S / N) :
    let G := FirstOrder.size r T
    let A := FirstOrder.quadraticGrowth κ θ c G
    let L := quadraticRateConstant H S A (d * (G / c)) θ T
    essentialKL ρ r T ≤ ENNReal.ofReal (L / N) ∧
      (ExchangeableOn ρ T → ∀ k, 0 < k → essentialMarginalError k ρ r T ≤
        ENNReal.ofReal (Real.sqrt (2 * k * L) / Real.sqrt N)) := by
  intro G A L
  obtain ⟨_,hw,_⟩ := h.equation
  have hl : 0 ≤ L := quadraticRateConstant_nonneg hH hS
    (FirstOrder.quadraticGrowth_nonneg _ hθ _ _) hθ hT.le
  have hu := h.quadratic.rate hN hT.le hθ hle hH h0 hdiff
  rw [(h.suprema hT hN hv (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0)).1] at hu
  refine ⟨hu, fun hex k hk => ?_⟩
  exact (essentialMarginalError_bound hk hw.toProbabilityData hv hex).trans
    ((ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hu (by positivity)) (by norm_num)).trans_eq
      (marginalError_rate_constant k N hl))

end JabinWang
