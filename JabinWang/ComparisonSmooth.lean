import JabinWang.ComparisonSteps
import JabinWang.ComparisonSpatial
import JabinWang.ComparisonPath
import JabinWang.QuadraticSlab

/-!
# The uniform particle estimate for smooth comparison densities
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

open FirstOrder

/-- Pair a field on space-time with each particle coordinate. -/
noncomputable def sample (e : Fin d → E) (g : ℝ → Fin d → Cell d → ℝ) (i : Fin N)
    (z : ℝ × (Fin N → Cell d)) := gradientVector e g (timePosition i z)

theorem Profile.score (h : Profile r c G) (W U) (e : Fin d → E) :
    referenceScore (N := N) e r (fields W U r) =
      sample e (quotientGradient (Function.uncurry r) (testGradient (Function.uncurry r))) := by
  funext i z
  refine Finset.sum_congr rfl fun j _ => congrArg (· • e j) ?_
  exact congrArg (· / r z.1 (z.2 i)) (congrFun (h.test.partial z.1 j).symm (z.2 i))

/-- The logarithmic tests of a smooth comparison profile. Z is the
primitive of the additional velocity acting on the lifted log profile. -/
def Steps (q : ℝ → (Fin N → Cell d) → ℝ) (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (τ t : ℝ) (r : ℝ → Cell d → ℝ) (Z : ℝ → ℝ) : Prop :=
  let P := fields W U r
  let R := velocityData W U r e F f
  let u := densityScore q w
  ∀ᵐ s ∂volume.restrict (Icc 0 t), Step q r u e P R (Profile.tests N e r R)
    τ s (empiricalDivergence q u e P s) (Z s)

theorem Path.steps (h : Path q w e F f κ W U τ t) (hr : Profile r c G) :
    Steps q w e F f W U τ t r 0 := by
  obtain ⟨_,_,_,hv⟩ := hr.representative h.positive W U e F f
  exact hr.steps h.positive h.basis h.expansion h.split h.field h.solution
    (h.endpoint (hv.traceReference hr.positive))

set_option maxHeartbeats 650000 in
/-- Relative entropy with respect to any smooth positive profile, with
a cost independent of its time derivative and higher spatial norms. -/
theorem Slab.smooth {Z : ℝ → ℝ} (h : Slab q w e F f κ W U τ t) (hr : Profile r c G)
    (hstep : Steps q w e F f W U τ t r Z) (hξ : Damping σ τ ξ η) (hθ : 0 < θ) :
    let g := quotientGradient (Function.uncurry r) (testGradient (Function.uncurry r))
    let P := fields W U r
    let R := velocityData W U r e F f
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ComparisonAt q (entropyCeiling q w f κ τ) r
      (densityScore q w) (sample e g) ξ η (θ / 2) (d * (G / c)) (quadraticGrowth κ θ c G)
      (residual q r P e R σ s + Z s) s := by
  intro g P R
  have hm := h.testing.measurable
  have hp := h.testing.nonneg
  have hK := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (kernelNorm_nonneg κ)
  obtain ⟨_, _, _, hv⟩ := hr.representative h.positive W U e F f
  have ht := hv.traceReference hr.positive
  have hend := h.endpoint ht
  unfold Steps at hstep
  have hred := hr.reduction h.particles (half_pos hθ) h.basis h.split hK h.testing
  have hb := hr.bounds h.split
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr h.particles).ne'
  filter_upwards [hstep, ae_restrict_mem measurableSet_Icc] with s hs hst
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hst.2
  have hd := h.testing.weak_defect (R := R) h.particles h.basis h.split h.field hst
    (h.finite s hst).fisher rfl r P τ
  simp only [weakIntegralsAt, materialEquation, mul_div_cancel_left₀ _ hn] at hd
  have hi := hs.comparison (w := w) (f := f) (κ := κ) (L := d * (G / c))
    h.particles (cost_nonneg d (half_pos hθ) (G / c)) hst.1 h.basis hK hm hp
    (fun a ha => h.testing.mass a (hsub ha))
    (fun a _ => ⟨hr.pos a, (hr.slice a).1.continuous.measurable, hr.mass a⟩)
    (fun a _ => hb a) (fun a ha => hend a (hsub ha)) hd h.defect.initial
    (fun a ha => h.defect.nonneg a (hsub ha))
    (fun i a _ => referenceScore_bound h.basis (hb a) hr.positive (hr.lower a) i)
    ((h.continuous ht).mono hsub) (ae_restrict_of_ae_restrict_of_subset hsub hred) hξ
  rw [hr.score] at hi
  exact hi

theorem Path.smooth (h : Path q w e F f κ W U τ t) (hr : Profile r c G)
    (hξ : Damping σ τ ξ η) (hθ : 0 < θ) :
    let g := quotientGradient (Function.uncurry r) (testGradient (Function.uncurry r))
    let P := fields W U r
    let R := velocityData W U r e F f
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ComparisonAt q (entropyCeiling q w f κ τ) r
      (densityScore q w) (sample e g) ξ η (θ / 2) (d * (G / c)) (quadraticGrowth κ θ c G)
      (residual q r P e R σ s) s := by
  simpa only [Pi.zero_apply,add_zero] using h.toSlab.smooth hr (h.steps hr) hξ hθ

end RoughReference

end JabinWang
