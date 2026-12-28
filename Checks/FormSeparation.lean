import JabinWang.ShearFormPerturbation
import Checks.FormCritical

/-!
# Strict separation of the two approximation procedures in four dimensions
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


theorem inverseSquare_not_approximable : ¬ FormApproximable inverseSquare := by
  change ¬ FormApproximable (power (m := 3) 2 ∘ transverse)
  rw [approximable_transverse (power_measurable _ _) (power_periodic _),
    power_approximable_iff (by decide)]
  norm_num

theorem criticalCompression_separation :
    (∃ G, UniformFormApproximation criticalCompression compressionRate basis G) ∧
      ¬ ∃ G, FieldApproximation criticalCompression compressionRate basis G := by
  refine ⟨(uniformFormApproximation_iff basis criticalCompression_div).mpr
    criticalCompression_form,?_⟩
  rintro ⟨G,hG⟩
  have hf := hG.approximable criticalCompression_div 0
  rw [criticalCompression_first] at hf
  exact inverseSquare_not_approximable hf

theorem criticalCompression_not_infinitesimal :
    ¬ InfinitesimalForm (fun x => ‖criticalCompression x‖) := by
  rw [← fieldApproximation_iff_infinitesimal (by decide) basis criticalCompression_div]
  exact criticalCompression_separation.2

/-- The weak L² example has a milder transverse singularity and still
admits approximation in form norm. -/
theorem endpoint_approximable : ∃ G, FieldApproximation endpointField 0 basis G := by
  rw [fieldApproximation_iff (by decide) basis.orthonormal endpoint_div]
  unfold endpointField
  rw [field_approximable basis.orthonormal (power_measurable _ _) (power_periodic _),
    power_approximable_iff (by decide)]
  norm_num

theorem low_and_critical :
    FormApproximable (power (m := 1) (3/4)) ∧
      FormApproximable (power (m := 2) (7/4)) ∧
      ¬ FormMultiplier (power (m := 2) 2) ∧
      FormMultiplier (power (m := 3) 2) ∧
      ¬ FormApproximable (power (m := 3) 2) := by
  rw [power_approximable_iff (by decide),power_approximable_iff (by decide),
    power_form_iff (by decide),power_form_iff (by decide),
    power_approximable_iff (by decide)]
  norm_num

end

end Checks.ShearBoundary

end JabinWang
