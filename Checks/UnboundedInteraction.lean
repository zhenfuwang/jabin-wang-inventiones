import JabinWang.ShearInteraction
import JabinWang.Theorem1Functions
import JabinWang.AbsoluteInteraction
import Checks.Uniform.Singular
import Checks.FirstOrder

/-!
# Theorem 1 with two inverse-square-root singularities

The external field is the shear from the earlier tests. The interaction
is the centered horizontal shear, evaluated at a displacement. Neither
has a second moment. The proof supplies the ordinary equations and
inequality (8) for every positive particle number.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

noncomputable def inverseRootKernel : Fin 2 → Cell 2 → ℝ :=
  shearInteraction 0 1 singularProfile

theorem inverseRootKernel_not_memLp :
    ¬ MemLp (inverseRootKernel 0) 2 (torusVolume 2) := by
  intro h
  have ht := h.add (memLp_const (circleMean singularProfile))
  apply singularProfile_cell_not_memLp
  exact ht.ae_eq (ae_of_all _ fun x => by
    simp [inverseRootKernel, shearInteraction, circleCentered])

theorem inverseRootKernel_data :
    IntegrableKernel inverseRootKernel 0 ∧
    NegSobolev (functionKernel inverseRootKernel) ∧
    DivergenceFreeKernel (functionKernel inverseRootKernel) ∧
    ∀ j, AbsolutePotential (inverseRootKernel j) := by
  have h : (0 : Fin 2) ≠ 1 := by decide
  exact ⟨shearInteraction_kernel singularProfile_measurable singularProfile_periodic
    singularProfile_integrable h, shearInteraction_mem singularProfile_integrable 0 1,
    shearInteraction_solenoidal singularProfile_integrable h,
    shearInteraction_absolute singularProfile_integrable 0 1⟩

theorem inverseRootKernel_theorem1 {N : ℕ} {t σ : ℝ} (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) :
    let F := shearField singularProfile
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let K := inverseRootKernel
    ¬ MemLp F 2 (torusVolume 2) ∧ ¬ MemLp (K 0) 2 (torusVolume 2) ∧
    FunctionFluxEquation K F r shearBasis σ t ∧
    FunctionEntropySolution p 0 shearBasis F 0 K 0 σ t ∧
    FunctionEstimate p r 0 shearBasis F 0 K 0 t σ σ 1 ∧
    ∀ s ∈ Icc 0 t, particleKL (torusVolume 2) (p s) (r s) ≤
      FirstOrder.extendedUpper p r (functionKernel K) 0 t σ σ 1 s := by
  intro F p r K
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨hK, hk, hd, ha⟩ := inverseRootKernel_data
  have hr := uniform_reference 2 t
  have hF := (singularShear_current N).1
  have he := singularShear_torusFlux hk σ t
  have heq := (functionFlux_iff_compact hK.density ht.le (hr.data (referenceExponent_mem 2)).1).mpr
    (he.1.interior.spaceTime ht le_rfl hr (referenceExponent_mem 2)
      hk hd.div_mem shearBasis_orthonormal hF).compact
  have hsol := uniform_solenoidal_closed N ht hσ e hk hd hF
  have h0 : absoluteKL (Measure.pi fun _ => torusVolume 2) (p 0) ≠ ∞ := by
    simp [p, absoluteKL, densityKL]
  have hw := (functionEntropySolution_iff_compact ht hσ e hK hk hd.div_mem hF ha
    (absolutePotential_zero 2) h0).mpr hsol.toCompactEntropySolution
  have hb := theorem1_functions hN ht hσ le_rfl zero_lt_one e hK hk hd.div_mem hF hr heq hw
  exact ⟨he.2, inverseRootKernel_not_memLp, heq, hw, hb,
    hb.continuous ht continuousOn_const (fun _ _ => by dsimp only [p]; exact continuousOn_const)⟩

end JabinWang.Checks
