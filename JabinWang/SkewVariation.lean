import JabinWang.SkewCurrent
import JabinWang.ExistenceSymmetric

/-!
# The skew correction on trial densities and derivative coordinates
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

namespace Potential

variable (A : Potential d)

/-- This expression only involves bounded coefficients of the potential.
It is defined on all states, before imposing the gradient constraint. -/
def variation (φ : SpaceTime N d → ℝ) (v : Population N d T) (z : SpaceTime N d) :=
  ∑ i, ∑ j, v.w (i,j) z * rotated A φ i j z

theorem variation_integrand (hφ : MovingConfiguration φ) (T : ℝ) :
    Integrand (A.variation (T := T) φ) :=
  Integrand.sum _ fun i => Integrand.sum _ fun j =>
    (Integrand.current (i,j)).mul (rotated_top A T hφ i j)

theorem variation_add (hφ : MovingConfiguration φ) (hψ : MovingConfiguration ψ)
    (v : Population N d T) (z : SpaceTime N d) :
    A.variation (fun z => φ z + ψ z) v z = A.variation φ v z + A.variation ψ v z := by
  simp only [variation, rotated, dx_add hφ hψ, mul_add, sum_add_distrib]

theorem variation_scale (hφ : MovingConfiguration φ) (c : ℝ)
    (v : Population N d T) (z : SpaceTime N d) :
    A.variation (fun z => c * φ z) v z = c * A.variation φ v z := by
  simp only [variation, rotated, dx_scale hφ, mul_sum, mul_left_comm _ c]

theorem variation_time (r : ℝ → ℝ) (v : Population N d T) (z : SpaceTime N d) :
    A.variation (fun z => r z.1) v z = 0 := by
  simp [variation, rotated, dx_time]

theorem variation_relabel {e : Perm N} (hf : Fixed v e) (u : Test N d T)
    (z : SpaceTime N d) :
    A.variation (u.relabel e).val v z = A.variation u.val v (shuffle d e z) := by
  unfold variation
  rw [← Equiv.sum_comp e (fun i => ∑ j, v.w (i,j) z * rotated A (u.relabel e).val i j z)]
  simp only [rotated, Test.relabel, dx_shuffle u.moving e, hf.2]
  rfl

/-- The exponential trial has gradient parallel to the test gradient.
No differentiation of the potential or integration by parts is needed. -/
theorem variation_witness (u : Test N d T) (h : TimeWeight T) (z : SpaceTime N d) :
    A.variation u.val (u.witness h).toState z = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have ht := A.transpose (z.2 i) (fun j => dx i j u.val z) (fun j => dx i j u.val z)
  have hz : (∑ j, rotated A u.val i j z * dx i j u.val z) = 0 := by
    unfold rotated
    linarith only [ht]
  calc
    _ = (∑ j, rotated A u.val i j z * dx i j u.val z) * (u.profile h z / h.tail z.1) := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      change dx i j (u.profile h) z * _ = _
      rw [u.profile_dx h]
      ring
    _ = 0 := by rw [hz, zero_mul]

end Potential

end Skew

end

end JabinWang
