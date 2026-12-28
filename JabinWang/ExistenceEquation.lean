import JabinWang.ExistenceEvolution
import JabinWang.ExistenceRegular
import JabinWang.ExistenceDensity

/-!
# The compact particle equation with the prescribed initial trace
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  {P : Initial N d} {v : Population N d T}

theorem generator_integral (hv : v.FiniteCost) (hg : Gradient v)
    {φ : SpaceTime N d → ℝ} (h : MovingConfiguration φ) :
    (∫ z, L.generator φ v z ∂region N d T) =
      (∫ z, regularParticleTest L.e L.F L.σ φ z ∂law v T) +
        particleInteraction (law v T) L.κ L.e φ := by
  have ht : Integrable (fun z => v.p z * dt φ z) (region N d T) :=
    v.mass.mul_of_top_left (dt_top T h)
  have hi (i : Fin N) (a : Fin d) (_ : a ∈ Finset.univ) :=
    (L.flux_integrand i a (dx_moving h i a) T).integrable v
  have hj (i) (_ : i ∈ Finset.univ) := integrable_finset_sum _ (hi i)
  unfold generator particleInteraction
  rw [integral_add ht (integrable_finset_sum _ hj), integral_finset_sum _ hj,
    (L.regular_law hv hg h).2, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (hi i), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [L.gradient_coordinate]
  exact L.flux_integral hv hg i a (dx_moving h i a)

theorem Evolution.compact_equation {L : System d E} (h : L.Evolution P T v) :
    CompactParticleEquation (density P v) L.e L.F L.κ L.σ T := by
  dsimp only [CompactParticleEquation]
  intro φ hφ hc
  rw [density_law P v T, density_initial]
  refine ⟨(L.regular_law h.finite h.gradient hφ).1, ?_⟩
  rw [← L.generator_integral h.finite h.gradient hφ, add_comm]
  exact h.equation ⟨φ,hφ,hc.terminal⟩

end System

end JabinWang.Existence
