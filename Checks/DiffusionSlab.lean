import Checks.DiffusionSlice
import Checks.HeatTensors
import JabinWang.TensorComponent
import JabinWang.EuclideanGradientLower
import JabinWang.GradientLowerScale

/-!
# The diffusion mismatch in three space-time norms
-/

namespace JabinWang
namespace Checks.DiffusionGradient
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {T s σ τ M : ℝ} {N k : ℕ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}


noncomputable def constant (M T : ℝ) := T / 2 * slope M T

theorem constant_pos (M : ℝ) (hT : 0 < T) : 0 < constant M T :=
  mul_pos (half_pos hT) (slope_pos M hT)

theorem slab_lower (hT : 0 < T) (hσ : 0 < σ) (hτ : 0 < τ) (hσM : σ + 1 ≤ M)
    (b : Fin k ↪ Fin N)
    (hw : GradientSlab (heatParticles N τ T) w shearBasis T)
    (hu : GradientSlab (tensorFlow k (heatProfile σ)) u shearBasis T) (i : Fin k) :
    constant M T * min (√k * |σ-τ|) 1 ≤
      ∫ z, ‖marginalGradient (torusVolume 2) b w i z - u i z‖
        ∂configurationMeasure (torusVolume 2) k T := by
  have hm := hw.project b
  have hi := (hm.data i).gradient
  have hj := (hu.data i).gradient
  change _ ≤ ∫ z, ‖(marginalGradient (torusVolume 2) b w i - u i) z‖
    ∂(volume.restrict (Ioc 0 T)).prod (Measure.pi fun _ => torusVolume 2)
  rw [constant, mul_assoc, integral_prod _ (hi.sub hj).norm]
  refine integral_late hT (hi.sub hj).norm.integral_prod_left
    (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  have hw' := hi.prod_right_ae
  have hu' := hj.prod_right_ae
  rw [restrict_Ioc_eq_restrict_Icc] at hw' hu'
  filter_upwards [hm.slices, hu.slices, hw', hu', ae_restrict_mem measurableSet_Icc]
    with s hg hg' hw'' hu'' hs
  intro hlate
  have hp : marginalFlow (torusVolume 2) b (heatParticles N τ T) s =
      productDensity k (heatProfile τ s) := by
    rw [marginalFlow, heatParticles_at N τ hs, marginalDensity_product b (mass hτ hs.1)]
  have hq : tensorFlow k (heatProfile σ) s = productDensity k (heatProfile σ s) := rfl
  exact (slice_all hT hσ hτ hσM hlate i).trans
    (JointGradient.product_distance shearBasis_orthonormal hg hg' hp hq (ordinary_test hτ s)
      (ordinary_test hσ s) i hw'' hu'' 1)

theorem lower (hT : 0 < T) (hσ : 0 < σ) (hτ : 0 < τ) (hσM : σ + 1 ≤ M)
    (hw : MarginalGradientEstimates (heatParticles N τ T) w shearBasis (heatProfile σ) T (1/2))
    (hk : 0 < k) (hle : k ≤ N) :
    let cost := fun j : ℕ => ENNReal.ofReal (constant M T * min (√((k:ℝ)^j * (σ-τ)^2)) 1)
    cost 1 ≤ marginalDerivativeError k w shearBasis (heatProfile σ) T ∧
    cost 2 ≤ euclideanSobolevError k (heatParticles N τ T) w shearBasis (heatProfile σ) T ∧
    cost 3 ≤ marginalSobolevError k (heatParticles N τ T) w shearBasis (heatProfile σ) T := by
  let b := Fin.castLEEmb hle
  have hh := hw.lower_bounds hk b (slab_lower hT hσ hτ hσM b hw.joint (hw.reference k))
  simpa only [sq_abs] using
    gradient_lower_scale (constant_pos M hT).le (abs_nonneg (σ-τ)) hk hh

end Checks.DiffusionGradient

end JabinWang
