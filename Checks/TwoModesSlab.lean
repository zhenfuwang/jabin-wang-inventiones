import Checks.TwoModesConstant
import Checks.TwoModesDerivative
import JabinWang.TensorComponent
import JabinWang.Theorem1W1MarginalFisher

/-!
# Lower bounds for arbitrary representatives of the weak gradients
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem slice_lower (ha : 0 < a) (hb : a ≤ 1) (hs : s ∈ Icc 0 T) (i : Fin k) :
    factor T * min (√k * a) 1 ≤
      ∫ x, |tensorPartial (profile a s) (cellPartial 1 (profile a s)) i x -
        tensorPartial (reference s) (cellPartial 1 (reference s)) i x|
        ∂Measure.pi fun _ => torusVolume 2 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    by_cases hk : 0 < k
    · exact (compare_order hk ha hs).trans (many_lower hk ha hb hs.1 i)
    · have : k = 0 := Nat.eq_zero_of_not_pos hk
      subst k
      exact (compare_single ha hs).trans (single_lower ha hb hs.1 i)

theorem slab_lower (hT : 0 < T) (ha : 0 < a) (hb : a ≤ 1)
    (b : Fin k ↪ Fin N) (hw : GradientSlab (particles a T N) w shearBasis T)
    (hu : GradientSlab (tensorFlow k reference) u shearBasis T) (i : Fin k) :
    T * factor T * min (√k * a) 1 ≤
      ∫ z, ‖marginalGradient (torusVolume 2) b w i z - u i z‖
        ∂configurationMeasure (torusVolume 2) k T := by
  have hm := hw.project b
  have hi := (hm.data i).gradient
  have hj := (hu.data i).gradient
  change _ ≤ ∫ z, ‖(marginalGradient (torusVolume 2) b w i - u i) z‖
    ∂(volume.restrict (Ioc 0 T)).prod (Measure.pi fun _ => torusVolume 2)
  rw [mul_assoc, integral_prod _ (hi.sub hj).norm]
  refine (time_integral_const hT.le _).symm.le.trans
    (integral_mono_ae (integrable_const _) (hi.sub hj).norm.integral_prod_left ?_)
  have hw' := hi.prod_right_ae
  have hu' := hj.prod_right_ae
  rw [restrict_Ioc_eq_restrict_Icc] at hw' hu' ⊢
  filter_upwards [hm.slices, hu.slices, hw', hu', ae_restrict_mem measurableSet_Icc]
    with s hg hg' hw'' hu'' hs
  have hp : marginalFlow (torusVolume 2) b (particles a T N) s =
      productDensity k (profile a s) := by
    rw [marginalFlow, particles_eq a N hs,
      marginalDensity_product b ((smooth ha.le hb T).mass s hs)]
  have hq : tensorFlow k reference s = productDensity k (reference s) := rfl
  exact (slice_lower ha hb hs i).trans (JointGradient.product_distance shearBasis_orthonormal
    hg hg' hp hq (profile_test ha.le hb s) (profile_test le_rfl zero_le_one s) i hw'' hu'' 1)

end JabinWang.Checks.TwoModes
