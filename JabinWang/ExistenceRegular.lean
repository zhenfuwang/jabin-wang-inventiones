import JabinWang.ExistenceSplitFlux
import JabinWang.CompactParticle

/-!
# Reconstructing the regular part of the weak equation
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  {φ : SpaceTime N d → ℝ}

theorem regular_eq (φ : SpaceTime N d → ℝ) (z : SpaceTime N d) :
    regularParticleTest L.e L.F L.σ φ z =
      dt φ z + ∑ i, ∑ a, L.regular i a (dx i a φ) z := by
  unfold regularParticleTest
  rw [mul_comm L.σ]
  simp only [movingTest, configurationTest, dt, jointLaplacian,
    inner_sum, real_inner_smul_right, regular, dx, jointPartial, outside,
    Finset.sum_add_distrib, Finset.sum_mul]
  ring

theorem gradient_coordinate (φ : SpaceTime N d → ℝ) (i : Fin N) (a : Fin d) :
    (fun z => ⟪(movingTest L.e φ).grad i z, L.e a⟫) = dx i a φ := by
  funext z
  simp [movingTest, configurationTest, dx, jointPartial, sum_inner, real_inner_smul_left,
    orthonormal_iff_ite.mp L.orthonormal]

variable {v : Population N d T}

theorem regular_law (hv : v.FiniteCost) (hg : Gradient v) (h : MovingConfiguration φ) :
    Integrable (regularParticleTest L.e L.F L.σ φ) (law v T) ∧
    (∫ z, regularParticleTest L.e L.F L.σ φ z ∂law v T) =
      (∫ z, v.p z * dt φ z ∂region N d T) +
        ∑ i, ∑ a, ∫ z, v.p z * L.regular i a (dx i a φ) z ∂region N d T := by
  have ht : Integrable (fun z => v.p z * dt φ z) (region N d T) :=
    v.mass.mul_of_top_left (dt_top T h)
  have hi (i : Fin N) (a : Fin d) := L.regular_integrable hv hg i a (dx_moving h i a)
  have hj (i) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ∑ a, v.p z * L.regular i a (dx i a φ) z) (region N d T) :=
    integrable_finset_sum _ fun a _ => hi i a
  rw [integrable_law, integral_law]
  simp only [L.regular_eq, mul_add, Finset.mul_sum]
  refine ⟨ht.add (integrable_finset_sum _ hj), ?_⟩
  rw [integral_add ht (integrable_finset_sum _ hj), integral_finset_sum _ hj]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun a _ => hi i a)

end System

end JabinWang.Existence
