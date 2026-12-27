import JabinWang.ExistenceVector
import JabinWang.ExistenceDensity
import JabinWang.ExistencePrefix
import JabinWang.DistributionGradient

/-!
# The gradient identity in Definition 2
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  (P : Initial N d) {v : Population N d T}

theorem distribution_gradient (hg : Gradient v) :
    DistributionGradient (density P v) (L.vector v) L.e T := by
  intro i j φ hφ η _ _ _
  have hh := hg.slices i j (static hφ)
  have hi : Integrable (fun z => v.p z * jointPartial i j φ z.2) (region N d T) :=
    v.mass.mul_of_top_left (moving_top T (static (partial_joint hφ i j)))
  have hj : Integrable (fun z => v.w (i,j) z * φ z.2) (region N d T) :=
    (v.current (i,j)).mul_of_top_left (moving_top T (static hφ))
  apply integral_eq_zero_of_ae
  filter_upwards [hh, ae_restrict_mem measurableSet_Ioc, hi.prod_right_ae, hj.prod_right_ae]
    with t ht htm hti htj
  simp only [L.coordinate, density_positive_time P v htm.1]
  erw [← integral_add hti htj]
  exact mul_eq_zero.mpr (.inr ht)

end System

end JabinWang.Existence
