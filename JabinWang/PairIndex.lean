import JabinWang.MultiIndex
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Double cancellation and pairs of words

Equations (24), (55) and the product appearing in Lemma 10. We keep
the original particle labels throughout the expansion.
-/

namespace JabinWang
open MeasureTheory

variable {X : Type*} {N p : ℕ}

/-- Each variable is centered with the other held fixed. -/
def DoubleCentered [MeasurableSpace X] (μ : Measure X) (φ : X → X → ℝ) : Prop :=
  (∀ z, ∫ x, φ x z ∂μ = 0) ∧ (∀ x, ∫ z, φ x z ∂μ = 0)

/-- One term of the expansion of the interaction sum to power `p`. -/
noncomputable def pairProduct (φ : X → X → ℝ) (I J : MultiIndex N p) (x : Fin N → X) : ℝ :=
  ∏ j, φ (x (I j)) (x (J j))

/-- No particle occurs exactly once across both words. A loop counts twice. -/
def Compatible (I J : MultiIndex N p) : Prop :=
  ∀ b, multiplicity I b + multiplicity J b ≠ 1

instance (I J : MultiIndex N p) : Decidable (Compatible I J) := by
  unfold Compatible
  infer_instance

end JabinWang
