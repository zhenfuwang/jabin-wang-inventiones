import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Mollification of weak derivatives

For a scalar field on a finite-dimensional real normed space, the weak
directional derivative is characterized by testing against smooth functions
of compact support. The translated reflected bump is such a test. The
reflection sign cancels the sign in the integration by parts formula.
-/

namespace JabinWang
open MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]

/-- The weak derivative of `f` along the constant vector `v` is represented by `g`. -/
def WeakPartial (μ : Measure G) (f g : G → ℝ) (v : G) : Prop :=
  ∀ ψ : G → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, f x * fderiv ℝ ψ x v ∂μ) = -∫ x, g x * ψ x ∂μ

variable [BorelSpace G] [FiniteDimensional ℝ G]

/-- Convolution with a smooth normalized bump centered at the origin. -/
noncomputable def mollify (μ : Measure G) (φ : ContDiffBump (0 : G)) (f : G → ℝ) : G → ℝ :=
  (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f)

variable {μ : Measure G} [μ.IsAddHaarMeasure] {f g : G → ℝ} {v : G}

/-- A compactly supported smooth kernel regularizes a locally integrable field. -/
theorem mollify_smooth (φ : ContDiffBump (0 : G)) (hf : LocallyIntegrable f μ) :
    ContDiff ℝ ∞ (mollify μ φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed hf

/-- Differentiate the mollification by differentiating the bump. -/
theorem fderiv_mollify (φ : ContDiffBump (0 : G)) (hf : LocallyIntegrable f μ) (x v : G) :
    fderiv ℝ (mollify μ φ f) x v =
      ∫ y, f y * fderiv ℝ (φ.normed μ) (x - y) v ∂μ := by
  have hc : HasCompactSupport (φ.normed μ) := φ.hasCompactSupport_normed
  have hd : ContDiff ℝ 1 (φ.normed μ) := φ.contDiff_normed
  rw [mollify, ← convolution_flip, (hc.hasFDerivAt_convolution_right _ hf hd x).fderiv,
    convolution_precompR_apply _ hf (hc.fderiv ℝ) (hd.continuous_fderiv le_rfl),
    convolution_def]
  simp only [flip_apply, lsmul_apply, smul_eq_mul, mul_comm]

/-- The classical derivative of the mollification equals the mollification
of the weak derivative. Only local integrability of the original field is
needed for differentiating the convolution. -/
theorem WeakPartial.mollify (h : WeakPartial μ f g v) (φ : ContDiffBump (0 : G))
    (hf : LocallyIntegrable f μ) (x : G) :
    fderiv ℝ (JabinWang.mollify μ φ f) x v = JabinWang.mollify μ φ g x := by
  let ψ := fun y => φ.normed μ (x - y)
  have hd : ContDiff ℝ ∞ (φ.normed μ) := φ.contDiff_normed
  have hψ : ContDiff ℝ ∞ ψ := hd.comp (contDiff_const.sub contDiff_id)
  have hs : HasCompactSupport ψ :=
    (φ.hasCompactSupport_normed (μ := μ)).comp_homeomorph (Homeomorph.subLeft x)
  have he (y : G) : fderiv ℝ ψ y v = -fderiv ℝ (φ.normed μ) (x - y) v := by
    have h₁ := (hd.differentiable (by simp) (x - y)).hasFDerivAt
    have h₂ := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have h₃ : HasFDerivAt ψ ((fderiv ℝ (φ.normed μ) (x - y)).comp (-ContinuousLinearMap.id ℝ G)) y :=
      h₁.comp y h₂
    rw [h₃.fderiv]
    simp
  have htest := h ψ hψ hs
  simp_rw [he, mul_neg, integral_neg] at htest
  rw [fderiv_mollify φ hf, JabinWang.mollify, convolution_eq_swap]
  simpa only [ψ, lsmul_apply, smul_eq_mul, mul_comm] using neg_injective htest

end JabinWang
