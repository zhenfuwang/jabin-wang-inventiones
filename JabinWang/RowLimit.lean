import JabinWang.ParticleAction
import JabinWang.WeightedConvolution

/-!
# Shifting spatial derivatives in particle tests

The continuous representative and its bounded gradient agree with the
input fields at almost every translated particle position. Consequently
the same smooth approximations work with the original measurable data.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {N d : ℕ} {E : Type*} {r v : ℝ → Cell d → ℝ}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {t c s M : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))}

/-- Uniformly bounded approximations of each translated derivative. -/
def RowApproximation (μ : Measure (ℝ × (Fin N → Cell d))) (r : ℝ → Cell d → ℝ)
    (P : ℝ → InteractionFields (Cell d) d) : Prop :=
  ∀ (j : Fin d) (i : Fin N),
    ∃ φ : ℕ → ℝ × Cell d → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧ (∀ n, SpacePeriodic (φ n)) ∧
      (∃ C : ℝ, ∀ n z, ‖φ n z‖ ≤ C ∧ ‖spacePartial j (φ n) z‖ ≤ C) ∧
      ∀ᵐ z ∂μ.prod (torusVolume d),
        Tendsto (fun n => φ n (z.1.1, z.1.2 i - z.2)) atTop (𝓝 (r z.1.1 (z.1.2 i - z.2))) ∧
        Tendsto (fun n => spacePartial j (φ n) (z.1.1, z.1.2 i - z.2)) atTop
          (𝓝 ((P z.1.1).grad j (z.1.2 i - z.2)))

end JabinWang
