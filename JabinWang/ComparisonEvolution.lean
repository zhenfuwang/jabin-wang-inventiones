import JabinWang.ComparisonLaw
import JabinWang.ComparisonScore

/-!
# The exact balance with the canonical scores of the input densities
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

theorem diffusion_congr {b b' : Fin N → State N d → E}
    (h : ∀ i, b i =ᵐ[μ] b' i) (u : Fin N → State N d → E) (σ τ : ℝ) :
    scoreDiffusion μ u b σ τ = scoreDiffusion μ u b' σ τ := by
  have he {x y : Fin N → State N d → E} (hx : ∀ i, x i =ᵐ[μ] y i) :
      scoreEnergy μ x = scoreEnergy μ y := by
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [hx i] with z hz
    rw [hz]
  have hc : scoreCross μ u b = scoreCross μ u b' := by
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [h i] with z hz
    rw [hz]
  have hd : ∀ i, (u-b) i =ᵐ[μ] (u-b') i := fun i => (ae_eq_refl (u i)).sub (h i)
  rw [scoreDiffusion, scoreDiffusion, he h, he hd, hc]

/-- The potential representation of the instantaneous interaction after
transferring the Hessian to the particle law and the second variable. -/
noncomputable def interactionRate (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → State N d → E) (e : Fin d → E)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ)
    (p : ℝ × Cell d → ℝ) (a : ℝ) : ℝ :=
  transposed W U p (spatialGradient p) (densityScore q w) e (particleSlice q a)

theorem evolution (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ τ T)
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (hc : 0 < c)
    (heq : CompactFluxEquation κ F (Function.curry p) e σ T)
    (hm : Measurable (Function.uncurry r)) (hv : ReferenceVersion r v T c) :
    ScoreEvolution (jointVolume N d) q (densityScore q w) (canonicalScore N e r)
      (interactionRate q w e (kernelMatrix hk hd) (kernelVector hk hd) p)
      (fun s => particleEntropy (torusVolume d) (q s) (v s))
      (entropyDefect q w f κ τ) σ τ T := by
  have hu := terminal hN hT hτ e hk hd hF h0 h
  obtain ⟨_, hq⟩ := h.traces
  have hb := balance hN hT hτ e hk hd hF h0 h hp hC hc heq hv
  have hs := right_mem_Icc.mpr hT.le
  have hr := hp.regular hC
  have hsamp := sample_mem (hr.score hc T) e.orthonormal hu.probability hs
  have hdiff := (diffusion_rate hu.probability.measurable hq.nonneg
    hu.score hsamp σ τ).div N
  have hy := rate (kernelSplit_chosen hk hd) e.orthonormal hr hc hC hT.le hu.probability
    hq.nonneg hu.score σ τ
  have hi := hy.sub hdiff
  simp only [production, add_sub_cancel_right] at hi
  have he (s) (hs : s ∈ Icc 0 T) :=
    curve_eq (hq.reference_endpoint hv.toTraceReference hs) w f κ τ
  refine ⟨hu.score, fun i => (hsamp i).ae_eq (score_eq hp hC hm q hs e i),
    hi.integrable T hs, ?_, ?_⟩
  · have hcont := (hb.ac hT.le).continuousOn
    rw [uIcc_of_le hT.le] at hcont
    exact hcont.congr fun s hs' => (he s hs').symm
  intro s hs'
  have ha := hb.increment s hs'
  unfold relativeRate at ha
  rw [he s hs', he 0 (left_mem_Icc.mpr hT.le), hu.defect.initial, zero_div, add_zero,
    ← hy.integral s hs'] at ha
  unfold production at ha
  rw [hi.integral s hs', diffusion_congr (score_eq hp hC hm q hs' e)] at ha
  rw [sub_eq_iff_eq_add.mp ha]
  unfold interactionRate
  ring

end RoughReference

end JabinWang
