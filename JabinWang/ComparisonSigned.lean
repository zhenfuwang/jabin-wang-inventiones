import JabinWang.ComparisonTranspose
import JabinWang.ComparisonDiffusion
import JabinWang.ComparisonClosure

/-!
# Closure of the exact entropy production identity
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

def SignedPrimitive (q : ℝ → (Fin N → Cell d) → ℝ) (w : Fin N → State N d → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (σ τ t : ℝ) (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (b : ℝ → ℝ) : Prop :=
  let H := curve q (entropyCeiling q w f κ τ) (Function.curry p)
  ∀ᵐ s ∂volume.restrict (Icc 0 t), H s - H 0 + (b s -
      integrated q (prescribed κ e F f σ p g) s) / N =
    production W U p g (densityScore q w) e σ τ (particleLaw (jointVolume N d) q s)

def Signed (q : ℝ → (Fin N → Cell d) → ℝ) (w : Fin N → State N d → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (σ τ t : ℝ) (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (b : ℝ × Cell d → ℝ) : Prop :=
  SignedPrimitive q w e F f κ W U σ τ t p g (integrated q b)

theorem Approximation.production_limit (h : Approximation vₙ gₙ p g c B C t)
    (hpath : Slab q w e F f κ W U τ t) (hs : s ∈ Icc 0 t) (σ : ℝ) :
    let μ := particleLaw (jointVolume N d) q s
    let u := densityScore q w
    Tendsto (fun n => production W U (vₙ n) (gₙ n) u e σ τ μ) atTop
      (𝓝 (production W U p g u e σ τ μ)) := by
  have hu := (hpath.testing.coordinates hpath.basis hs (hpath.finite s hs).fisher).1
  exact (h.transposed_limit hpath.split hpath.probability hs hu e).2.add
    ((diffusion_limit h.scores hpath.basis hpath.probability hs hu σ τ).div_const _)

theorem Approximation.signed_primitive {Y : ℝ → ℝ} (h : Approximation vₙ gₙ p g c B C t)
    (hpath : Slab q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) {bₙ : ℕ → ℝ → ℝ}
    (hu : ∀ n, SignedPrimitive q w e F f κ W U σ τ t (vₙ n) (gₙ n) (bₙ n))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), Tendsto (fun n => bₙ n s)
      atTop (𝓝 (Y s))) :
    SignedPrimitive q w e F f κ W U σ τ t p g Y := by
  let A := entropyCeiling q w f κ τ
  have hi := h.curve_limit hpath (left_mem_Icc.mpr hpath.positive.le) A
  have hl := h.prescribed_integral hk hd hpath σ
  unfold SignedPrimitive at hu ⊢
  filter_upwards [ae_all_iff.mpr hu, hb, hl, ae_restrict_mem measurableSet_Icc]
    with s hs hheat hsrc hst
  have hh := h.curve_limit hpath hst A
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hh.sub hi).add ((hheat.sub hsrc).div_const (N : ℝ)))
    (h.production_limit hpath hst σ) (Eventually.of_forall hs)

theorem Approximation.signed (h : Approximation vₙ gₙ p g c B C t)
    (hpath : Path q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) {bₙ : ℕ → ℝ × Cell d → ℝ}
    (hu : ∀ n, Signed q w e F f κ W U σ τ t (vₙ n) (gₙ n) (bₙ n))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), Tendsto (fun n => integrated q (bₙ n) s)
      atTop (𝓝 (integrated q b s))) :
    Signed q w e F f κ W U σ τ t p g b := by
  exact h.signed_primitive hpath.toSlab hk hd (bₙ := fun n => integrated q (bₙ n)) hu hb

end RoughReference

end JabinWang
