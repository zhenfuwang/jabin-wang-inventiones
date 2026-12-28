import JabinWang.SplitCoefficients

/-!
# A common choice of traces before estimating the interaction
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder
variable {R A G J K : ℝ}

/-- The signed balance of Lemma 2 on common endpoints. The diffusion
floor can be optimized without selecting any new versions. -/
structure ComparisonTraces (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r v : ℝ → Cell d → ℝ) (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σ τ T c : ℝ) : Prop where
  particles : EndpointSolution ρ q w e F f κ τ T
  reference : ReferenceVersion r v T c
  gradient : GradientSlab ρ w e T
  fisher : RelativeFisherData ρ w e r T
  defect : EntropyDefect (entropyDefect q w f κ τ) T
  measurable : Measurable (Function.uncurry r)
  integrable : IntervalIntegrable (interactionSigned ρ κ r) volume 0 T
  inequality : ∀ β, 0 < β → β ≤ τ →
    Lemma2Bound ρ q w e r v κ f (interactionSigned ρ κ r) σ τ β T
      ((gradientMaximum r T).toReal / c)

theorem comparison_traces (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T) :
    ∃ q w v, ComparisonTraces ρ q w e r v F f κ σ τ T c := by
  obtain ⟨hi,hj,_,q,w,hq,hg,hf,hdef,⟨v,hv⟩,hL⟩ :=
    lemma2_closed hN hT hτ e hk hd hF h0 hsol hc hr heq
  exact ⟨q,w,v,hq,hv,hg,hf,hdef,hr.measurable,hi.neg.sub hj,
    fun β hβ hle => hL v hv β _ hβ hle (hr.euclidean_log_bound hc)⟩

theorem ComparisonTraces.absorb (h : ComparisonTraces ρ q w e r v F f κ σ τ T c)
    (hT : 0 ≤ T) (hβ : 0 < β) (hle : β ≤ τ)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      0 ≤ particleEntropy (torusVolume d) (ρ t) (r t) ∧
      |interactionSigned ρ κ r t| ≤ β / 2 * fisherRate ρ w e r t +
        J * (particleEntropy (torusVolume d) (ρ t) (r t) + 1 / N)) :
    SplitBalance ρ q w e r v κ f σ τ β T ((gradientMaximum r T).toReal / c) J :=
  (h.inequality β hβ hle).split_balance hT hβ h.particles.version h.reference h.measurable
    h.defect h.integrable h.fisher hb
end JabinWang
