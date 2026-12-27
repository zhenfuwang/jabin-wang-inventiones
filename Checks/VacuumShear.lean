import Checks.VacuumProfile
import JabinWang.Theorem2Energy
import JabinWang.FunctionEstimate

/-!
# Vanishing viscosity with two non-square-integrable velocities and vacuum
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.VacuumShear

variable {T t σ τ B C : ℝ}


noncomputable def K := shearInteraction (0 : Fin 2) 1 singularProfile

theorem kernel : IntegrableKernel K 0 :=
  shearInteraction_kernel singularProfile_measurable singularProfile_periodic
    singularProfile_integrable (by decide)

theorem rough : (¬ MemLp (K 0) 2 (torusVolume 2)) ∧
    ¬ MemLp (shearField singularProfile) 2 (torusVolume 2) := by
  refine ⟨fun h => singularProfile_cell_not_memLp ?_,
    shearField_not_memLp singularProfile_measurable singularProfile_cell_not_memLp⟩
  have he : (fun x : Cell 2 => singularProfile (x 1)) =
      K 0 + (fun _ => circleMean singularProfile) := by
    funext x
    simp [K,shearInteraction,circleCentered]
  rw [he]
  exact h.add (memLp_const _)

theorem pointwise (hσ : 0 ≤ σ) (T : ℝ) :
    PointwiseReferenceEquation (functionKernel K) (shearField singularProfile) 0
      (profile σ) shearBasis σ T := by
  have hd : DivergenceFreeKernel (functionKernel K) :=
    shearInteraction_solenoidal singularProfile_integrable (by decide)
  refine ae_of_all _ fun t => ae_of_all _ fun x => ?_
  rw [heat,hd _ (((smooth hσ T).slice t).reflect x)]
  simp [Fin.sum_univ_two,horizontal,shearField,real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal,functionKernel,K,shearInteraction]

theorem flux (hσ : 0 ≤ σ) (hT : 0 < T) :
    FunctionFluxEquation K (shearField singularProfile) (profile σ) shearBasis σ T := by
  have hr := smooth hσ T
  have hk := shearInteraction_mem singularProfile_integrable (0 : Fin 2) 1
  have hd : DivergenceFreeKernel (functionKernel K) :=
    shearInteraction_solenoidal singularProfile_integrable (by decide)
  exact (functionFlux_iff_compact kernel.density hT.le
    ((hr.regularity hT.le).data (referenceExponent_mem 2)).1).mpr
    (hr.compactFlux hT hk hd.div_mem shearBasis_orthonormal (singularShear_current 1).1
      (pointwise hσ T))

/-- Any other first order solution with these initial data and zero
viscosity coincides almost everywhere with the stationary profile. -/
theorem uniqueness {r : ℝ → Cell 2 → ℝ} (hT : 0 < T)
    (hr : W1Reference r T 0 B C)
    (he : FunctionFluxEquation K (shearField singularProfile) r shearBasis 0 T)
    (hi : r 0 =ᵐ[torusVolume 2] profile 0 0) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] profile 0 0) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) →
      ∀ t ∈ Icc 0 T, r t = profile 0 0) := by
  obtain ⟨hu,hv⟩ := integrable_kernel_uniqueness (EuclideanSpace.basisFun (Fin 2) ℝ)
    hT (singularShear_current 1).1 le_rfl kernel hr he (reference le_rfl hT.le)
    (flux le_rfl hT) hi
  exact ⟨hu.mono fun t ht => ht.trans (EventuallyEq.of_eq (stationary t)),fun hc t ht =>
    (hv hc (smooth le_rfl T).smooth.continuous.continuousOn ht).trans (stationary t)⟩

theorem limit {ν : ℕ → ℝ} (hT : 0 < T) (hn : ∀ n, 0 ≤ ν n)
    (hν : Tendsto ν atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => Function.uncurry (profile (ν n)))
      (Function.uncurry (profile 0)) atTop (Icc 0 T ×ˢ univ) := by
  refine integrable_kernel_continuous_limit (EuclideanSpace.basisFun (Fin 2) ℝ) hT
    (singularShear_current 1).1 kernel le_rfl hn hν (fun n => reference (hn n) hT.le)
    (fun n => flux (hn n) hT) (reference le_rfl hT.le) (flux le_rfl hT) ?_
    (fun n => (smooth (hn n) T).smooth.continuous.continuousOn)
    (smooth le_rfl T).smooth.continuous.continuousOn
  simp only [fun n => initial (ν n) 0]
  simp [squareGap]

end Checks.VacuumShear

end JabinWang
