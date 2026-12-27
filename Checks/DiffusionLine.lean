import Checks.DiffusionTest
import Checks.HeatTensors
import Checks.TangentialKernel
import JabinWang.Theorem1W1MarginalFisher
import JabinWang.InviscidSmoothSlab
import JabinWang.Noninteracting

/-!
# Two diffusivities with the same singular interaction and initial data
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}


theorem regularity (hT : 0 ≤ T) (hσ : 0 < σ) :
    ∃ B, Inviscid.W1Reference (heatProfile σ) T (1/2) B B :=
  (heat_reference hσ T).w1Reference_of_le hT le_rfl

theorem flux (hT : 0 < T) (hσ : 0 < σ) :
    CompactFluxEquation lineKernel (shearField singularProfile) (heatProfile σ) shearBasis σ T :=
  (heat_reference hσ T).compactFlux hT lineKernel_mem lineKernel_solenoidal.div_mem
    shearBasis_orthonormal (singularShear_current 1).1 (heat_line_equation hσ T)

theorem flux_zero (hT : 0 < T) (hσ : 0 < σ) :
    CompactFluxEquation 0 (shearField singularProfile) (heatProfile σ) shearBasis σ T :=
  (heat_reference hσ T).compactFlux hT NegSobolev.zero DivergenceFreeKernel.zero.div_mem
    shearBasis_orthonormal (singularShear_current 1).1 (heat_shear_equation σ T)

theorem tangent (hτ : 0 < τ) (N : ℕ) (T s : ℝ) :
    TangentialKernel lineKernel (heatParticles N τ T s) := by
  intro j
  by_cases hj : j = 0
  · subst j
    right
    intro i x
    let t := min T (max 0 s)
    change jointPartial i 0 (productDensity N (heatProfile τ t)) x = 0
    rw [(product_partials (ordinary_test hτ t) x i 0).1, heat_horizontal, Pi.zero_apply, zero_mul]
  · left
    simp [lineKernel, hj]

theorem solution (hT : 0 < T) (hτ : 0 < τ) (N : ℕ) :
    EntropySolution (heatParticles N τ T) shearBasis (shearField singularProfile) 0 lineKernel τ T := by
  have hr := heat_reference hτ T
  have hm := moving_tensor hr (by norm_num) N
  have hF := (singularShear_current N).1
  have hi := hm.interior hT.le shearBasis_orthonormal hF
    (tensor_equation hr (heat_shear_equation τ T) N)
  have hh := add_tangential_kernel lineKernel_solenoidal lineKernel_mem shearBasis_orthonormal
    (hm.density hT.le) (tangent hτ N T) hi
  exact ⟨_, (hh.weak hT.le).compact hT hτ (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem hF.measurable⟩

theorem symmetric (N : ℕ) (τ T : ℝ) : ExchangeableOn (heatParticles N τ T) T :=
  ae_of_all _ fun _ => productDensity_exchangeable _ _ _

theorem estimates (hT : 0 < T) (hσ : 0 < σ) (hτ : 0 < τ) (hN : 0 < N)
    (hw : CompactEntropySolution (heatParticles N τ T) w shearBasis
      (shearField singularProfile) 0 lineKernel τ T) :
    MarginalGradientEstimates (heatParticles N τ T) w shearBasis (heatProfile σ) T (1/2) := by
  obtain ⟨B,hr⟩ := regularity hT.le hσ
  exact theorem1_w1_marginal_fisher hN hT hτ (by norm_num : (0:ℝ) < 1/2)
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current N).1 hr (flux hT hσ) hw
    ((heatParticles_initial N hT.le τ σ).trans_ne ENNReal.zero_ne_top)

end Checks.DiffusionGradient

end JabinWang
