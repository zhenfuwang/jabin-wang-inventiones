import JabinWang.Lemma2Traces

/-!
# Equation (41) from the two PDEs, independently of the decomposition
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

/-- One choice of traces and of the weak particle gradient works for
every admissible kernel decomposition and every diffusion lower bound. -/
structure Equation41 (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r v : ℝ → Cell d → ℝ) (F : Cell d → E) (f : Cell d → ℝ)
    (κ : KernelDistribution d) (σ τ T c : ℝ) : Prop
    extends ComparisonTraces ρ q w e r v F f κ σ τ T c where
  balance : ∀ {W U K β}, KernelSplit κ W U K → 0 ≤ K → 0 < β → β ≤ τ →
    SplitBalance ρ q w e r v κ f σ τ β T ((gradientMaximum r T).toReal / c)
      (equation41Cost κ U r T β c)

theorem equation41 (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ τ T)
    (hc : 0 < c) (hr : TorusReferenceData r T c) (heq : CompactFluxEquation κ F r e σ T)
    (ha : curvatureRate r T ≠ ⊤) :
    ∃ q w v, Equation41 ρ q w e r v F f κ σ τ T c := by
  obtain ⟨G,hG⟩ := SingularFlow.first_order hr
  obtain ⟨q,w,v,h⟩ := comparison_traces hN hT hτ e hk hd hF h0 hsol hc hG heq
  have hs := h.particles.sections e hT hτ hk hd hF.measurable h0
  refine ⟨q,w,v,h,?_⟩
  intro W U K β hW hK hβ hle
  exact h.absorb hT.le hβ hle (hW.slab_bound hK (hW.velocity_size hK) hN hβ
    e.orthonormal hs h.particles.version hr hc hT.le heq ha)

theorem Equation41.estimate (h : Equation41 ρ q w e r v F f κ σ τ T c)
    (hK : KernelSplit κ W U K) (hB : 0 ≤ K) (hc : 0 < c)
    (hβ : 0 < β) (hle : β ≤ τ) (hs : s ∈ Icc 0 T) :
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N +
      β / 2 * fisherIntegral ρ w e r s + 1 / N ≤
      Real.exp (equation41Cost κ U r T β c * s) *
        (particleEntropy (torusVolume d) (ρ 0) (r 0) + 1 / N +
          lemma2Coefficient N (initialBoltzmann ρ) κ f β
            ((gradientMaximum r T).toReal / c) s * s * |σ-τ|) :=
  (h.balance hK hB hβ hle).gronwall hβ (equation41Cost_nonneg κ U r T hβ hc)
    h.particles.version h.reference h.defect hs
end JabinWang
