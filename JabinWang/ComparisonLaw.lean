import JabinWang.ComparisonPrimitive
import JabinWang.ComparisonEndpoint

/-!
# Entropy production for a distributional first-order solution
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open FirstOrder

variable {μ : Measure (State N d)}

open SingularFlow

variable {T : ℝ}

/-- The rate is evaluated on the particle law at one time. Both
potentials enter through first-order terms. -/
noncomputable def relativeRate (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → State N d → E) (e : Fin d → E)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (σ τ a : ℝ) : ℝ :=
  production W U p (spatialGradient p) (densityScore q w) e σ τ (particleSlice q a)

theorem selected_balance (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ τ T)
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (hc : 0 < c)
    (heq : CompactFluxEquation κ F (Function.curry p) e σ T) :
    IntegralBalance (curve q (entropyCeiling q w f κ τ) (Function.curry p))
      (relativeRate q w e (kernelMatrix hk hd) (kernelVector hk hd) p σ τ) T := by
  have hu := terminal hN hT hτ e hk hd hF h0 h
  have hv := hp.regular hC
  obtain ⟨_, hq⟩ := h.traces
  have hy := rate (kernelSplit_chosen hk hd) e.orthonormal hv hc hC hT.le hu.probability
    hq.nonneg hu.score σ τ
  refine curve_balance hq hT.le hu.ceiling (hp.reference hc).toTraceReference hy ?_
  obtain ⟨_, hb⟩ := control e hv hC hF hk hd
  have hw := heat_balance hv hC e.orthonormal hF hk hd hb.locally_integrable hT
    (selected_interior hp hC hT.le heq)
  have hg : Envelope (spatialGradient p) C := fun j => ae_of_all _ (hv.grad_bound j)
  apply ae_Icc_of_interior
  intro t ht
  have hu' := Path.of_endpoint hN ht hτ e hk hd hF h0 h
  have hx := hu'.balance (hu'.signed_rule hk hd hC σ c B C) hv hc hC hp.mass ht.2 hw hb hg hC
  simpa only [Signed, SignedPrimitive, prescribed, sub_self, zero_div, add_zero] using hx

theorem balance (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ τ T)
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (hc : 0 < c)
    (heq : CompactFluxEquation κ F (Function.curry p) e σ T) (hv : ReferenceVersion r v T c) :
    IntegralBalance (curve q (entropyCeiling q w f κ τ) v)
      (relativeRate q w e (kernelMatrix hk hd) (kernelVector hk hd) p σ τ) T := by
  have hb := selected_balance hN hT hτ e hk hd hF h0 h hp hC hc heq
  have hu := hv.unique (hp.reference hc) hT
  refine ⟨hb.integrable, fun s hs => ?_⟩
  unfold curve referencePairing
  rw [hu hs, hu (left_mem_Icc.mpr hT.le)]
  exact hb.increment s hs

theorem log_balance (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ τ T)
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (hc : 0 < c)
    (heq : CompactFluxEquation κ F (Function.curry p) e σ T) (hv : ReferenceVersion r v T c) :
    let W := kernelMatrix hk hd
    let U := kernelVector hk hd
    let A := particlePairing q (absoluteRate (densityScore q w) e f U τ)
    IntegralBalance (referencePairing q v)
      (fun a => A a - N * relativeRate q w e W U p σ τ a) T :=
  pairing_balance hN (h.production hN hT hτ e hk hd hF h0).2.1
    (balance hN hT hτ e hk hd hF h0 h hp hC hc heq hv)

end RoughReference

end JabinWang
