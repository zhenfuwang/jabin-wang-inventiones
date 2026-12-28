import JabinWang.ExistenceFlux

/-!
# Linearity of the generator in the test
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  {φ ψ : SpaceTime N d → ℝ}

theorem flux_add (h : MovingConfiguration φ) (g : MovingConfiguration ψ)
    (i : Fin N) (a : Fin d) (v : Population N d T) (z : SpaceTime N d) :
    L.flux i a (fun z => φ z + ψ z) v z = L.flux i a φ v z + L.flux i a ψ v z := by
  have he (j : Fin d) : pairing i j (fun z => φ z + ψ z) v z =
      pairing i j φ v z + pairing i j ψ v z := by
    unfold pairing
    rw [dx_add h g]
    ring
  simp only [flux, siteFlux, he, mul_add, add_mul, Finset.sum_add_distrib]
  ring

theorem flux_scale (h : MovingConfiguration φ) (c : ℝ) (i : Fin N) (a : Fin d)
    (v : Population N d T) (z : SpaceTime N d) :
    L.flux i a (fun z => c * φ z) v z = c * L.flux i a φ v z := by
  have he (j : Fin d) : pairing i j (fun z => c * φ z) v z = c * pairing i j φ v z := by
    unfold pairing
    rw [dx_scale h]
    ring
  simp only [flux,siteFlux,mul_add,mul_sub,Finset.mul_sum,he,mul_assoc]
  simp only [mul_left_comm _ c]

theorem generator_add (u w : Test N d T) (v : Population N d T) (z : SpaceTime N d) :
    L.generator (u.add w).val v z = L.generator u.val v z + L.generator w.val v z := by
  simp only [Test.add, generator, dt_add u.moving w.moving, dx_add u.moving w.moving,
    L.flux_add (dx_moving u.moving _ _) (dx_moving w.moving _ _), Finset.sum_add_distrib]
  ring

theorem generator_scale (u : Test N d T) (c : ℝ) (v : Population N d T) (z : SpaceTime N d) :
    L.generator (u.scale c).val v z = c * L.generator u.val v z := by
  simp only [Test.scale, generator, dt_scale u.moving, dx_scale u.moving,
    L.flux_scale (dx_moving u.moving _ _), mul_add, Finset.mul_sum, mul_left_comm (v.p z) c]

end System

end JabinWang.Existence
