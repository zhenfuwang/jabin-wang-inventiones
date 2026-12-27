import JabinWang.ComparisonSmooth
import JabinWang.SingularSource
import JabinWang.SmoothReferenceFlux

/-!
# Separating the heat operator from the nonlinear transport source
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

open SingularFlow

/-- Heat operator on the logarithm prescribed by the mean-field
equation, expressed entirely through spatial derivatives. -/
noncomputable def prescribed (κ : KernelDistribution d) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (σ : ℝ)
    (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) :=
  logHeat e σ p (source κ F f e p g) g

noncomputable def integrated (q : ℝ → (Fin N → Cell d) → ℝ)
    (b : ℝ × Cell d → ℝ) (s : ℝ) :=
  ∫ z, movingSum N b z ∂particleLaw (jointVolume N d) q s

/-- The signed error is the difference of two weak pairings. The
first can converge even without convergence in norm of Laplacians. -/
noncomputable def error (q : ℝ → (Fin N → Cell d) → ℝ) (κ : KernelDistribution d)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (σ : ℝ)
    (p b : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) (s : ℝ) :=
  integrated q b s - integrated q (prescribed κ e F f σ p g) s

namespace Profile

theorem gradient_eq (h : Profile r c G) (a) :
    testGradient (Function.uncurry r) a = fun j => cellPartial j (r a) :=
  funext fun j => h.test.partial a j

theorem logarithmic_gradient (h : Profile r c G) :
    testGradient (fun z : ℝ × Cell d => Real.log (r z.1 z.2)) =
      quotientGradient (Function.uncurry r) (testGradient (Function.uncurry r)) := by
  funext a j x
  rw [quotientGradient, h.gradient_eq]
  exact (congrFun (h.log_grad a j) x).trans (logScore_eq (h.slice a) (h.pos a) j x)

theorem logarithmic_lap (h : Profile r c G) (he : Orthonormal ℝ e) (a x) :
    let p := Function.uncurry r
    testLap (fun z => Real.log (p z)) (a,x) =
      (∑ j, cellPartial j (cellPartial j (r a)) x) / r a x -
        testPower e (quotientGradient p (testGradient p)) (a,x) := by
  intro p
  rw [power_eq he, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hl := congrFun ((h.log_test.derivative j).partial a j) x
  rw [h.log_grad, h.log_mixed] at hl
  simpa only [p, quotientGradient, h.gradient_eq, Function.uncurry_apply_pair, sq] using hl

theorem transport (h : Profile r c G) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hs : KernelSplit κ W U K)
    (F : Cell d → E) (f) (a x) :
    let p := Function.uncurry r
    let g := testGradient p
    let R := velocityData W U r e F f
    source κ F f e p g (a, x) =
      -((∑ j, ⟪R.drift a x, e j⟫ * cellPartial j (r a) x) +
        r a x * (f x + R.divMean a x)) := by
  intro p g R
  have hu (j) : ⟪R.drift a x, e j⟫ = velocity κ F e (r a) j x := by
    change ⟪F x + meanVelocity W U r (fields W U r) e a x, e j⟫ = _
    rw [inner_add_left, hs.meanVelocity_eq (h.slice a) (fun _ => rfl)]
    simp [velocity, hk.convolution_test (h.slice a), sum_inner, real_inner_smul_left,
      orthonormal_iff_ite.mp he]
  have hv : R.divMean a x = kernelConvolution (kernelDiv κ) () (r a) x :=
    (hs.meanDivergence_eq (P := fields W U r) (h.slice a) (fun _ => rfl) x).trans
      (hd.convolution_test (h.slice a) () x).symm
  simp only [source, FlowEnergy.adv, g, p, h.gradient_eq, Function.curry_uncurry, hu, hv, divergence]

theorem residual_point (h : Profile r c G) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hs : KernelSplit κ W U K)
    (F : Cell d → E) (f) (σ a x) :
    let p := Function.uncurry r
    let g := testGradient p
    let P := fields W U r
    let R := velocityData W U r e F f
    (materialEquation P e R).dt a x / r a x + f x + R.divMean a x -
      σ * (R.lap a x / r a x) =
      heatOperator σ (fun z => Real.log (p z)) (a,x) - prescribed κ e F f σ p g (a,x) := by
  intro p g P R
  have hl : R.lap a x = ∑ j, cellPartial j (cellPartial j (r a)) x := by
    simp only [R, velocityData, singularReference, fields, kernelFields, classicalFields,
      Equiv.symm_apply_apply]
  erw [heatOperator, h.log_time a x, h.logarithmic_lap he a x, prescribed, logHeat,
    h.transport he hk hd hs F f a x, hl]
  have hdt : (materialEquation P e R).dt a x = deriv (fun s => r s x) a +
      ∑ j, ⟪R.drift a x,e j⟫ * cellPartial j (r a) x := rfl
  rw [hdt]
  change _ = _ - (_ / r a x + σ * testPower e (quotientGradient p g) (a,x))
  field_simp [(h.pos a x).ne']
  ring

end Profile

end RoughReference

end JabinWang
