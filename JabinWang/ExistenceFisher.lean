import JabinWang.ExistenceVector
import JabinWang.ExistenceDensity

/-!
# Fisher data on every prefix
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  (P : Initial N d) {v : Population N d T}

theorem fisher_integrand (v : Population N d T) (s : ℝ) (i : Fin N) :
    (fun z => ‖L.vector v i z‖ ^ 2 / density P v z.1 z.2) =ᵐ[region N d s]
      (fun z => ∑ j, v.I (i,j) z) := by
  filter_upwards [density_ae P v s] with z hz
  rw [hz, L.squared_over_density]

theorem fisher (hv : v.FiniteCost) (hs : s ≤ T) : FisherData (density P v) (L.vector v) s := by
  refine ⟨fun i => (L.vector_measurable v i).aestronglyMeasurable, fun i => ?_, fun i => ?_⟩
  · filter_upwards [density_ae P v s, L.vector_vacuum v hv hs i] with z hz hw hp
    exact hw (hz.symm.trans hp)
  exact (integrable_finset_sum _ fun j _ =>
    (hv.action (i,j)).mono_measure (region_le N d hs)).congr (L.fisher_integrand P v s i).symm

theorem fisher_identity (hv : v.FiniteCost) (hs : s ≤ T) :
    (∑ i, ∫ z, ‖L.vector v i z‖ ^ 2 / density P v z.1 z.2 ∂region N d s) =
      ∑ k, ∫ z, v.I k z ∂region N d s := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => (integral_congr_ae (L.fisher_integrand P v s i)).trans ?_
  exact integral_finset_sum _ fun j _ => (hv.action (i,j)).mono_measure (region_le N d hs)

end System

end JabinWang.Existence
