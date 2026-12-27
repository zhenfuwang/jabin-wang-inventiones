import Checks.VacuumProfile
import Checks.LineSingular
import JabinWang.Theorem1Energy

/-!
# A singular interaction and initially vanishing density in the first order comparison
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.VacuumShear

variable {T t σ τ B C : ℝ}


theorem line_value (hσ : 0 ≤ σ) (ht : 0 ≤ t) :
    kernelConvolution lineKernel 0 (profile σ t) 0 = amplitude σ t := by
  have hr := smooth hσ t
  have he (a : ℝ) :
      profile σ t (0 - MeasurableEquiv.finTwoArrow.symm (a,0)) = profile σ t 0 := by
    simp [profile,cosinePotential]
  rw [lineKernel_mem.convolution_test (hr.slice t)]
  simp only [lineKernel,if_true,integral_cell_sub (hr.periodic t) 0,
    hr.mass t (right_mem_Icc.mpr ht),he]
  simp [profile,cosinePotential]

theorem line_equation (hσ : 0 ≤ σ) (T : ℝ) :
    PointwiseReferenceEquation lineKernel (shearField singularProfile) 0
      (profile σ) shearBasis σ T := by
  refine ae_of_all _ fun t => ae_of_all _ fun x => ?_
  rw [heat,lineKernel_solenoidal _ (((smooth hσ T).slice t).reflect x)]
  simp [Fin.sum_univ_two,horizontal,shearField,real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal,lineKernel]

theorem line_flux (hσ : 0 ≤ σ) (hT : 0 < T) :
    CompactFluxEquation lineKernel (shearField singularProfile) (profile σ) shearBasis σ T :=
  (smooth hσ T).compactFlux hT lineKernel_mem lineKernel_solenoidal.div_mem
    shearBasis_orthonormal (singularShear_current 1).1 (line_equation hσ T)

/-- Strict positivity at positive times cannot give the uniform floor on
the open slab. A lower bound there would persist at the initial trace. -/
theorem no_positive_slab (hσ : 0 ≤ σ) (hT : 0 < T) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x ∂torusVolume 2, c ≤ profile σ t x := by
  intro h
  have hr : W1Reference (profile σ) T c 2 (2*π) :=
    { reference hσ hT.le with lower := h }
  obtain ⟨p,hp,_⟩ := SingularFlow.select hr hT shearBasis_orthonormal
    (singularShear_current 1).1 lineKernel_mem (line_flux hσ hT)
  have he := FlowEnergy.selected_eq hp hT (smooth hσ T).smooth.continuous.continuousOn
    (left_mem_Icc.mpr hT.le)
  have hx : c ≤ profile σ 0 (fun _ => 1/2) := by
    rw [← he]
    exact hp.lower _
  rw [zero] at hx
  exact hc.not_ge hx

theorem line_uniqueness {r : ℝ → Cell 2 → ℝ} (hT : 0 < T) (hτ : 0 < τ)
    (hr : W1Reference r T 0 B C)
    (he : CompactFluxEquation lineKernel (shearField singularProfile) r shearBasis τ T)
    (hi : r 0 =ᵐ[torusVolume 2] profile τ 0) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[volume] profile τ t) ∧
    (ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ) → EqOn r (profile τ) (Icc 0 T)) := by
  have h := theorem1_weak_uniqueness hT hτ (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem (singularShear_current 1).1 hr he
    (reference hτ.le hT.le) (line_flux hτ.le hT) hi
  exact ⟨h.1, fun hc => h.2 hc (smooth hτ.le T).smooth.continuous.continuousOn⟩

/-- A family to which neither the positive-density theorem nor the
integrable-kernel comparison applies. -/
theorem line_limit {ν : ℕ → ℝ} (hT : 0 < T) (hτ : 0 < τ) (hn : ∀ n, 0 ≤ ν n)
    (hν : Tendsto ν atTop (𝓝 τ)) :
    (¬ ∃ g : Cell 2 → ℝ, Integrable g (torusVolume 2) ∧
      ∀ φ, PeriodicTest φ → lineKernel 0 φ = ∫ x, g x * φ x ∂torusVolume 2) ∧
    (¬ MemLp (shearField singularProfile) 2 (torusVolume 2)) ∧
    (∀ t ∈ Icc 0 T, 0 < kernelConvolution lineKernel 0 (profile τ t) 0) ∧
    TendstoUniformlyOn (fun n => Function.uncurry (profile (ν n)))
      (Function.uncurry (profile τ)) atTop (Icc 0 T ×ˢ univ) ∧
    TendstoUniformlyOn (fun n => FlowEnergy.integratedGap (canonicalGrad (profile τ))
      (canonicalGrad (profile (ν n)))) (fun _ => 0) atTop (Icc 0 T) := by
  refine ⟨lineKernel_not_integrable,
    shearField_not_memLp singularProfile_measurable singularProfile_cell_not_memLp,?_,?_⟩
  · intro t ht
    rw [line_value hτ.le ht.1]
    exact amplitude_pos _ _
  refine theorem1_weak_continuous_limit hT hτ (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem (singularShear_current 1).1 hν
    (reference hτ.le hT.le) (line_flux hτ.le hT)
    (fun n => reference (hn n) hT.le) (fun n => line_flux (hn n) hT) ?_
    (smooth hτ.le T).smooth.continuous.continuousOn
    (fun n => (smooth (hn n) T).smooth.continuous.continuousOn)
  simp only [fun n => initial (ν n) τ]
  simp [squareGap]

end Checks.VacuumShear

end JabinWang
