import Checks.SingularTheorem
import JabinWang.UniformRigidity

/-!
# Zero entropy production with a nonzero singular interaction

The Frobenius norm of the line kernel is exactly one half, while
the divergence contribution in (9) vanishes. The uniform solution
exists and any entropy solution from these data agrees with it.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

theorem lineKernel_frobenius : frobeniusNegativeNorm lineKernel = 1 / 2 := by
  refine le_antisymm lineKernel_frobenius_size.norm_le ?_
  rw [← lineKernel_norm, lineKernel_solenoidal.norm_eq]
  exact lineKernel_mem.frobenius_bounds.1

theorem lineKernel_uniform_unique {N : ℕ} {t σ : ℝ} (hn : 0 < N) (ht : 0 < t) (hσ : 0 < σ) :
    let F := shearField singularProfile
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let m := Measure.pi (fun _ : Fin N => torusVolume 2)
    ClosedEntropySolution p 0 shearBasis F 0 lineKernel σ t ∧
    productionRate lineKernel 0 σ = 0 ∧
    ∀ ρ w, CompactEntropySolution ρ w shearBasis F 0 lineKernel σ t → ρ 0 =ᵐ[m] p 0 →
      ParticleVersion ρ p t ∧ ClosedEntropySolution p w shearBasis F 0 lineKernel σ t ∧
      ∀ s ∈ Icc 0 t, totalFisher ρ w s = 0 := by
  intro F p m
  have hu := (lineKernel_theorem1 hn ht hσ).2.2.1
  refine ⟨hu, lineKernel_solenoidal.production_zero _, ?_⟩
  intro ρ w hw hi
  have hF := (singularShear_current N).1
  have hz := hw.uniform hσ shearBasis_orthonormal lineKernel_mem lineKernel_solenoidal hF hi
  have hp : ParticleVersion ρ p t := ⟨hw.measurable, measurable_const, hi, hz.mono fun _ h => h.1⟩
  have he : ClosedEntropySolution p w shearBasis F 0 lineKernel σ t := by
    refine hw.closed ht hσ (EuclideanSpace.basisFun (Fin 2) ℝ)
      lineKernel_mem lineKernel_solenoidal.div_mem hF hp hu.nonneg hu.mass ?_
    intro _ s hs
    refine ⟨traceFilter t s, traceFilter_neBot ht hs, le_rfl, fun φ _ _ => ?_⟩
    exact tendsto_const_nhds.congr' (hp.symm.pairing s φ)
  refine ⟨hp, he, fun s hs => ?_⟩
  rw [hp.totalFisher hs.2]
  exact (he.uniform hσ shearBasis_orthonormal lineKernel_mem lineKernel_solenoidal hF
    (ae_eq_refl _) hs).2

end JabinWang.Checks
