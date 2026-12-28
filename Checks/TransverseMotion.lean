import JabinWang.ShearTransverseTheorem1
import Checks.FormExistence
import Checks.ShearExposure

/-!
# A transverse interaction and a compressible perturbation at the obstruction
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


variable {N : ℕ} {T σ : ℝ}

def transverseCompression (x : Cell 4) := sine 1 x • basis 1

theorem transverseCompression_div :
    BoundedDivergence transverseCompression compressionRate basis := by
  have h := compressing_div.sub roughPart_div
  rw [sub_zero] at h
  have he : compressing - roughPart = transverseCompression := by
    funext x
    exact add_sub_cancel_left (roughPart x) (transverseCompression x)
  rwa [he] at h

theorem transverseCompression_top : MemLp transverseCompression ∞ (torusVolume 4) :=
  (sine_test 1).memLp_top_cell.of_le transverseCompression_div.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [transverseCompression,norm_smul,basis.orthonormal.norm_eq_one,mul_one])

theorem drift_compression :
    BoundedDivergence (drift + transverseCompression) compressionRate basis := by
  simpa only [zero_add] using divergence_free.add transverseCompression_div

theorem cross_transverse :
    TransverseKernel (m := 3) crossKernel (fun _ => cosine 0) 1 :=
  ⟨zero_le_one,fun _ => ⟨(cosine_test 0).1.continuous.measurable,(cosine_test 0).2,
    (cosine_test 0).integrable,fun _ _ => rfl⟩,fun _ => cosine_bound 0⟩

/-- A nonzero transverse drift and a nonparallel interaction do not
restore solvability for the borderline exchangeable initial law. -/
theorem cross_obstruction (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (ρ : ℝ → State N 3 → ℝ)
    (h₀ : ρ 0 =ᵐ[base N 3] data N) (hp : ProbabilityData ρ T) :
    ¬ CompactParticleEquation ρ basis (drift + transverseCompression) crossKernel σ T := by
  intro h
  have hg := speed_of_divergence basis divergence_free
  exact (distinct hN one_pos one_pos).2 (transverse_necessary_top hσ hT basis cross_transverse
    hg.measurable hg.integrable transverseCompression_div.measurable transverseCompression_top
    (obstruction hN (parallel_zero 3)).1 hp h h₀)

end

end Checks.ShearBoundary

end JabinWang
