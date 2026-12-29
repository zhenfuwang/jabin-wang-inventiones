import JabinWang.JFA

/-!
# Regression checks for the kinetic fluctuation

The one-particle drift is zero but the mean force still contributes.
A label that occurs once in each word survives the ordinary double
centering test and is removed by the kinetic cancellation.
-/

namespace JabinWang.Checks.JFA

open JabinWang.JFA MeasureTheory
open scoped RealInnerProductSpace

example : (rightWords (fun _ : Fin 2 => (0 : Fin 3))).card = 3 := by decide

example : Compatible (![0,1] : MultiIndex 2 2) ![1,0] := by decide

example : (![0,1] : MultiIndex 2 2) ∉ effective 2 2 := by decide

variable {X Z V : Type*} [MeasurableSpace Z] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {μ : Measure Z} {π : Z → X} {K : X → X → V} {S : Z → V}

example (h0 : ∀ x, K x x = 0) (z : Fin 1 → Z) :
    remainder μ π K S z = -⟪S (z 0), field μ π K (π (z 0))⟫ := by
  rw [remainder_eq (by decide) h0]
  simp

variable [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] [CompleteSpace V] [IsProbabilityMeasure μ]

example {M : ℝ} (hK : BoundedForce K M) (hs : VelocityScore μ π S)
    (hF : Integrable (fun z => ‖S z‖ ^ 2) μ) :
    (∫ z, fluctuation μ π K S (z 0) (z 1) * fluctuation μ π K S (z 1) (z 0)
      ∂iid μ 2) = 0 :=
  orthogonal_terms hK hs hF (a := (0,1)) (b := (1,0)) (by decide)

-- No score integrability enters the diffusion cost at zero diffusivity.
example (u s : ℝ) : 0 * ‖u‖ ^ 2 + crossDiff 0 0 u s = 0 := by
  rw [diffusion_equal_identity, zero_mul]

example (u s : ℝ) :
    -(‖u‖ ^ 2 + crossDiff 1 0 u s) ≤ ‖s‖ ^ 2 / 4 := by
  have h := (diffusion_vanishing (V := ℝ) zero_le_one u s).2
  linarith

example {σ : ℝ} : mismatch σ σ = 0 := by
  simp [mismatch]

end JabinWang.Checks.JFA
