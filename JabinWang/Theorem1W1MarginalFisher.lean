import JabinWang.Theorem1W1Rate
import JabinWang.Theorem1MarginalFisher

/-!
# Fisher projection for references with one bounded weak derivative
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

theorem Inviscid.W1Reference.score (hr : W1Reference r T c B C) :
    ScoreSlab r T c (FirstOrder.size r T) := by
  refine ⟨⟨hr.lower, ?_⟩, hr.measurable, firstOrderSize_nonneg _ _ _,
    (intrinsic hr).mono fun _ h => h.mono fun _ hx => hx.2⟩
  filter_upwards [hr.spatial] with s hs
  obtain ⟨g, hg, _⟩ := hs.gradient
  refine ⟨hg.integrable, fun j => ?_⟩
  have he : canonicalGrad r s j =ᵐ[torusVolume d] g j :=
    ae_restrict_of_ae (SingularFlow.canonical_gradient hg j)
  refine ⟨(hg.integrable_grad j).congr he.symm, ?_⟩
  intro ψ hψ
  rw [← hg.weak j ψ hψ]
  exact integral_congr_ae (he.mul (ae_eq_refl ψ))

/-- Relative Fisher projection and weak derivative control for every
witness of the joint distributional gradient, up to the last time. -/
theorem theorem1_w1_marginal_fisher (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : CompactEntropySolution ρ w e F f κ τ T)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞) :
    MarginalGradientEstimates ρ w e r T c := by
  obtain ⟨v, hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  have ha := (hv.toReferenceVersion.initial_kl hT.le hN hsol.toProbabilityData).1.mp h0
  have h := hsol.gradientSlab hT hτ e hk hd hF ha
  exact h.marginal_estimates e hT.le hc hr.score hv.toReferenceVersion

end JabinWang
