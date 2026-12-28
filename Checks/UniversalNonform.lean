import Checks.ExponentialCost
import JabinWang.ShearNonformSolvability

/-!
# All initial laws for a compressible field outside the form class
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


theorem universal_compression {a : ℝ} (ha : 0 < a) :
    ∃ g : Cell 3 → ℝ, Speed g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x ∂torusVolume 3) ≤ a ∧
      let F := field basis g + criticalCompression
      BoundedDivergence F compressionRate basis ∧ ¬ FormMultiplier (fun x => ‖F x‖) ∧
      ∀ {N : ℕ} {T σ : ℝ}, 0 < N → 0 < T → 0 < σ → ∀ p : State N 3 → ℝ,
        FiniteEntropyDensity (base N 3) p → ∃ ρ w,
          Theorem1Solution p ρ w basis F compressionRate crossKernel σ σ T ∧
          ShiftedControl p ρ T (currentCoefficient N crossKernel compressionRate σ T) := by
  obtain ⟨A,h⟩ := mixed_input
  obtain ⟨g,hg,hn,hi,hd,hf,he⟩ := transverse_nonform (by decide : 2 ≤ 3) ha basis
    criticalCompression_div h.transverse criticalCompression_form
  exact ⟨g,hg,hn,hi,hd,hf,fun hN hT hσ => he hN hT hσ le_rfl
    cross_data.1 cross_data.2.1 cross_transverse⟩

end

end Checks.ShearBoundary

end JabinWang
