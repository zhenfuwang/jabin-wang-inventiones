import JabinWang.ComparisonError
import JabinWang.ComparisonEntropyLimit
import JabinWang.ComparisonFisherLimit
import JabinWang.ComparisonTransportLimit

/-!
# A closed comparison principle in the first-order topology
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
  {t s σ τ θ β K G B c M ξ η : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open FirstOrder

/-- Integral estimate on a shorter slab. The first-order comparison
fields are the density, its spatial gradient and the distributional
heat operator of its logarithm. -/
def Bound (q : ℝ → (Fin N → Cell d) → ℝ) (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (σ τ ξ η θ c C t : ℝ) (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (b : ℝ × Cell d → ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), ComparisonAt q (entropyCeiling q w f κ τ)
    (Function.curry p) (densityScore q w) (sample e (quotientGradient p g)) ξ η (θ / 2)
    (d * (C / c)) (quadraticGrowth κ θ c C) (error q κ e F f σ p b g s) s

theorem Path.profile (h : Path q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hr : Profile r c G)
    (hξ : Damping σ τ ξ η) (hθ : 0 < θ) :
    Bound q w e F f κ σ τ ξ η θ c G t (Function.uncurry r) (testGradient (Function.uncurry r))
      (heatOperator σ (fun z => Real.log (r z.1 z.2))) := by
  obtain ⟨_, _, _, hv⟩ := hr.representative h.positive W U e F f
  have hend := h.endpoint (hv.traceReference hr.positive)
  have hstep := hr.steps h.positive h.basis h.expansion h.split h.field h.solution hend
  have hK := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (kernelNorm_nonneg κ)
  filter_upwards [h.smooth hr hξ hθ, hstep, ae_restrict_mem measurableSet_Icc]
    with s hs hst hat
  haveI := h.probability.spacetime_finite hat.2
  rw [hr.residual_eq hat h.basis hk hd hK h.split h.field hst σ] at hs
  exact hs

/-- Only the signed heat pairing requires a separate limiting argument.
The essential gradient bound G in the conclusion may be sharper than
the pointwise envelope C used to justify dominated convergence. -/
theorem Approximation.close (h : Approximation vₙ gₙ p g c B C t)
    (hpath : Path q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hm : ∀ n a, (∫ x, vₙ n (a,x) ∂torusVolume d) = 1)
    {bₙ : ℕ → ℝ × Cell d → ℝ}
    (hu : ∀ n, Bound q w e F f κ σ τ ξ η θ c G t (vₙ n) (gₙ n) (bₙ n))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), Tendsto (fun n => integrated q (bₙ n) s)
      atTop (𝓝 (integrated q b s))) :
    Bound q w e F f κ σ τ ξ η θ c G t p g b := by
  let A := entropyCeiling q w f κ τ
  have hi := h.curve_limit hpath (left_mem_Icc.mpr hpath.positive.le) A
  have hl := h.prescribed_integral hk hd hpath σ
  unfold Bound at hu ⊢
  filter_upwards [ae_all_iff.mpr hu, hb, hl, ae_restrict_mem measurableSet_Icc]
    with s hs hheat hsrc hst
  have hH := h.curve_limit hpath hst A
  have hI := h.information hpath hst
  have hJ := h.integral hpath hst hm hpath.ceiling
  have hL := (hH.add (hI.const_mul (ξ - θ / 2))).add
    ((hheat.sub hsrc).div_const (N : ℝ))
  have hR := (hi.add_const (η * (d * (G / c)) ^ 2 * s)).add
    (hJ.const_mul (quadraticGrowth κ θ c G))
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hs)

end RoughReference

end JabinWang
