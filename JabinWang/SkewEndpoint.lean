import JabinWang.SkewComparison
import JabinWang.ComparisonFisher
import JabinWang.SkewReferenceTrace

/-!
# Closing the skew transport estimate at the terminal time
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ}
  {K θ ξ β : ℝ}

variable {l : ℝ × Cell d → ℝ}

open RoughReference FirstOrder
variable {M L ξ₀ C₀ R₀ : ℝ}

open SingularFlow

theorem Selected.terminal (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T) :
    Terminal q w f κ τ T := by
  have ht := h.prepared.testing
  have hf := h.prepared.fisher
  exact ⟨h.prepared.solution.toProbabilityData,
    (ht.coordinates e.orthonormal (Set.right_mem_Icc.mpr hT.le) hf).1,
    ht.continuousOn_ceiling hT.le e.orthonormal (kernelSplit_chosen hk hd) hF hf τ,
    (h.absolute_balance hN hT hτ e.orthonormal hk hd hF).defect⟩

theorem Selected.endpoint (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T)
    (hp : SelectedDensity r p T c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hg : Envelope (spatialGradient p) G) (hG : 0 ≤ G)
    (heq : ReferenceEquation A κ F (Function.curry p) e σ T)
    (hθ : 0 < θ) (hξ : Damping σ τ ξ η) (hle : θ / 2 ≤ ξ) :
    let H := curve q (entropyCeiling q w f κ τ) (Function.curry p)
    ∀ s ∈ Icc 0 T, H s + retained q w e p (spatialGradient p) ξ θ s ≤
      shiftedUpper N (H 0) (quadraticGrowth κ θ c G) (η * (d * (G/c)) ^ 2) s := by
  have hu := h.terminal hN hT hτ e hk hd hF
  have hv := hp.regular hC
  obtain ⟨_,hb⟩ := control e hv hC hF hk hd
  have hw := (heq.interior (selected_reference hp hC) hT.le).heat_balance
    hv hC e.orthonormal hF hk hd hb.locally_integrable hT
  obtain ⟨_,hq⟩ := h.traces
  refine hu.endpoint_of_local hT e.orthonormal hq hp hc hC ?_
  intro H t ht
  have hpath := h.path hN ht hτ e hk hd hF
  have href := ((selected_prefix hp ht.2.le).reference hc).toTraceReference
  exact hpath.estimate hk hd hv hc hC hp.mass href ht.2 hw hb hg hG hθ hξ hle

/-- All comparisons use the intrinsic essential gradient bound of the
original density, independently of the chosen extension. -/
theorem Selected.estimate (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : ReferenceEquation A κ F r e σ T)
    (hv : ReferenceVersion r v T c) : Estimate ρ q w e r v κ f T σ τ c := by
  obtain ⟨p,hp,_⟩ := heq.select hr hT e.orthonormal hF hk
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  obtain ⟨z,hz,hg⟩ := RoughReference.extend hr hp hC hT
  have he := heq.transfer hT.le hz
  have hu := h.terminal hN hT hτ e hk hd hF
  obtain ⟨_,hq⟩ := h.traces
  exact hu.estimate hT e.orthonormal h.version hq hc hr hv hz hC fun _ _ _ hθ hξ hle =>
    h.endpoint hN hT hτ e hk hd hF hz hc hC hg (firstOrderSize_nonneg _ _ _) he hθ hξ hle

end Skew

end

end JabinWang
