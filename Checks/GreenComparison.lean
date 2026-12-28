import JabinWang.GreenUniformStart
import JabinWang.ShearFormThreshold

/-!
# A supercritical speed at a uniform transverse start
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


open Shear.Green Existence

/-- The time-integrated drift can be controlled uniformly on a
class of occupations even when the quadratic form estimate fails. -/
theorem supercritical_transport {σ B T : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    (¬ FormMultiplier (power (m := 3) (5/2))) ∧
    (∀ μ : Measure (Cell 3), [IsFiniteMeasure μ] → μ ≪ torusVolume 3 →
      Transport (torusVolume 3) μ σ B T → Integrable (power (5/2)) μ) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (μ : Measure (Cell 3)) [IsFiniteMeasure μ],
      μ ≪ torusVolume 3 → Transport (torusVolume 3) μ σ B T →
      (∫ y, ‖power (5/2) y - truncate (power (5/2)) n y‖ ∂μ) < ε := by
  have hi := power_integrable (a := 5/2) (by decide : 0 < 3) (by norm_num)
  refine ⟨?_,fun μ _ ha h => integrable_uniform_start (by decide) hσ hB hT ha h hi,?_⟩
  · rw [power_form_iff (by decide)]
    norm_num
  exact fun ε hε => uniform_tail (by decide) hσ hB hT one_pos zero_le_one zero_le_one
    Measure.AbsolutelyContinuous.rfl (volume_transport 3) (power_measurable _ _) hi hi hε

end

end Checks.ShearBoundary

end JabinWang
