import JabinWang.SkewSteps
import JabinWang.ComparisonEstimate
import JabinWang.ComparisonIdentity
import JabinWang.SkewReferenceBalance

/-!
# Cancellation of the skew velocity in the entropy comparison and signed identity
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

theorem Path.bound (h : Path A q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hθ : 0 < θ) (hξ : Damping σ τ ξ η) (c B C G : ℝ) :
    Principle A q w e σ t c B C G (BoundPrimitive q w e F f κ σ τ ξ η θ c G t) :=
  ⟨fun hr _ => h.profile hk hd hr (h.steps hr) hξ hθ,
    fun ha hm hu hb => ha.close_primitive h.toSlab hk hd hm hu hb⟩

theorem Path.signed (h : Path A q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hC : 0 ≤ C) (σ c B G : ℝ) :
    Principle A q w e σ t c B C G (SignedPrimitive q w e F f κ W U σ τ t) :=
  ⟨fun hr hp => h.signed_profile hk hd hr hp hC σ (h.steps hr),
    fun ha _ hu hb => ha.signed_primitive h.toSlab hk hd hu hb⟩

/-- Neither the growth constant nor the viscosity cost contains the
size of the common skew coefficient. -/
theorem Path.estimate (h : Path A q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1)
    (hr : TraceReference (Function.curry p) t c) (hT : t < T)
    (hbal : A.Balance p (source κ F f e p g) g σ T)
    (hb : SourceControl F (source κ F f e p g) R₀)
    (hg : Envelope g G) (hG : 0 ≤ G)
    (hθ : 0 < θ) (hξ : Damping σ τ ξ η) (hle : θ / 2 ≤ ξ) :
    let H := curve q (entropyCeiling q w f κ τ) (Function.curry p)
    ∀ s ∈ Icc 0 t, H s + retained q w e p g ξ θ s ≤
      shiftedUpper N (H 0) (quadraticGrowth κ θ c G) (η * (d * (G/c)) ^ 2) s :=
  h.estimate_of_bound hp hc hr hθ hξ hle
    ((h.bound hk hd hθ hξ c B C G).balance h.basis h.probability h.current
      (fun _ => h.gradients) hp hc hC hm hT hbal hb hg hG)

/-- The cancellation is exact at the level of the signed production
integral, before the entropy inequality and Grönwall are used. -/
theorem Path.identity (h : Path A q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1) (hT : t < T)
    (hbal : A.Balance p (source κ F f e p g) g σ T)
    (hb : SourceControl F (source κ F f e p g) R₀) :
    let H := curve q (entropyCeiling q w f κ τ) (Function.curry p)
    ∀ᵐ s ∂volume.restrict (Icc 0 t), H s - H 0 =
      production W U p g (densityScore q w) e σ τ (particleLaw (base N d) q s) := by
  have hg : Envelope g C := fun j => ae_of_all _ (hp.grad_bound j)
  have hx := (h.signed hk hd hC σ c B C).balance h.basis h.probability h.current
    (fun _ => h.gradients) hp hc hC hm hT hbal hb hg hC
  simpa only [SignedPrimitive,prescribed,sub_self,zero_div,add_zero] using hx

end Skew

end

end JabinWang
