import JabinWang.DivergenceSize
import Checks.Drift.ShearField
import Checks.Drift.SingularProfile
import Checks.Drift.UniformCurrent

/-!
# A zero-divergence field outside the earlier drift hypotheses

The uniform particle law sees a genuine weak current for this shear.
The velocity has neither an essential bound nor a second moment. This
checks the drift assumptions separately from the other PDE hypotheses.
-/

namespace JabinWang.Checks
open MeasureTheory

noncomputable def singularShear : ReferenceEquation (Cell 2) (EuclideanSpace ℝ (Fin 2)) :=
  ⟨0, 0, 0, 0, fun _ => shearField singularProfile⟩

/-- The same field works for every particle count and every coordinate. -/
theorem singularShear_current (N : ℕ) :
    BoundedDivergence (shearField singularProfile) 0 shearBasis ∧
    (∀ t, TestedCurrent (N := N) (fun _ _ => 1) singularShear shearBasis t) ∧
    (¬ ∃ B : ℝ, ∀ᵐ x ∂volume, ‖shearField singularProfile x‖ ≤ B) ∧
    ∀ i : Fin N, ¬ MemLp (singularShear.lift i) 2
      (particleLaw (Measure.pi fun _ => torusVolume 2) (fun _ _ => 1) 1) := by
  have hdiv := shearField_divergence singularProfile_measurable singularProfile_periodic
    singularProfile_integrable
  have hR (q x) : singularShear.drift q x = shearField singularProfile x := rfl
  have hi : Integrable (fun x => ‖shearField singularProfile x‖) (torusVolume 2) := by
    simp only [shearField_norm]
    exact singularProfile_cell_integrable.norm
  have hb : BoundedDivergence (shearField singularProfile) 0 shearBasis :=
    ⟨hdiv.measurable, hdiv.periodic, hdiv.div_measurable, fun _ _ => rfl, MemLp.zero,
      hdiv.divergence⟩
  exact ⟨hb, fun t => uniform_testedCurrent shearBasis t hR hdiv.measurable hi,
    shearField_unbounded singularProfile_measurable singularProfile_cell_not_memLp,
    fun i h => shearField_not_memLp singularProfile_measurable singularProfile_cell_not_memLp
      (memLp_of_uniform_lift i hR hdiv.measurable h)⟩

end JabinWang.Checks
