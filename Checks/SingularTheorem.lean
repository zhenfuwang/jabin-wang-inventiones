import Checks.LineNorm
import Checks.Uniform.Singular
import Checks.FirstOrder

/-!
# Theorem 1 with a singular interaction and an unbounded external field

The line interaction has no integrable density and the external field
has no second moment. Both divergences vanish. We verify the solution
hypotheses and specialize the estimate to the exact kernel norm.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

theorem lineKernel_theorem1 {N : ℕ} {t σ : ℝ} (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) :
    let F := shearField singularProfile
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let M := FirstOrder.coefficient p r 0 t σ σ 1
    ¬ MemLp F 2 (torusVolume 2) ∧ CompactFluxEquation lineKernel F r shearBasis σ t ∧
    ClosedEntropySolution p 0 shearBasis F 0 lineKernel σ t ∧
    ClosedEstimate p r 0 shearBasis F 0 lineKernel t σ σ 1 ∧
    ∀ s ∈ Icc 0 t, particleKL (torusVolume 2) (p s) (r s) ≤
      ENNReal.ofReal (Real.exp (M * (3 / 4) * s)) * (1 / N) := by
  intro F p r M
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hr := uniform_reference 2 t
  have hF := (singularShear_current N).1
  have he := singularShear_torusFlux hk σ t
  have heq := (he.1.interior.spaceTime ht le_rfl hr (referenceExponent_mem 2)
    hk hd shearBasis_orthonormal hF).compact
  have hsol := uniform_solenoidal_closed N ht hσ e hk lineKernel_solenoidal hF
  have hw := hsol.toCompactEntropySolution
  have hb := theorem1_compact hN ht hσ le_rfl zero_lt_one e hk hd hF hr heq ⟨0, hw⟩
  refine ⟨he.2, heq, hsol, hb.closed hN ht hσ e hk hd hF hw, ?_⟩
  have hu := hb.continuous ht continuousOn_const (fun _ _ => continuousOn_const)
  intro s hs
  refine (hu s hs).trans_eq ?_
  have hz : particleKL (torusVolume 2) (p 0) (r 0) = 0 := by
    simp [p, r, particleKL, densityKL, productDensity]
  change FirstOrder.extendedUpper p r lineKernel 0 t σ σ 1 s = _
  dsimp only [FirstOrder.extendedUpper]
  rw [lineKernel_norm, show (1 : ℝ) / 2 + (1 / 2) ^ 2 = 3 / 4 by norm_num, hz]
  simp [M]

end JabinWang.Checks
