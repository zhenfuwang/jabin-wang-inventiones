import JabinWang.ExistenceSystem
import JabinWang.ExistenceGradient
import JabinWang.ExistenceTest
import JabinWang.ExistenceSiteForm

/-!
# The weak generator in first order form
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)

/-- Only bounded coefficients act on the signed derivatives. The matrix
contribution differentiates the density and the test together. -/
noncomputable def flux (i : Fin N) (a : Fin d) (b : SpaceTime N d → ℝ)
    (v : Population N d T) (z : SpaceTime N d) :=
  (v.p z * particleRow (L.U a) i z - v.w (i,a) z * L.σ) * b z -
    (∑ j, pairing i j b v z * particleRow (L.W a j) i z) + siteFlux (L.multiplier a) i b v z

noncomputable def generator (φ : SpaceTime N d → ℝ) (v : Population N d T)
    (z : SpaceTime N d) :=
  v.p z * dt φ z + ∑ i, ∑ a, L.flux i a (dx i a φ) v z

theorem flux_integrand (i : Fin N) (a : Fin d) {b : SpaceTime N d → ℝ}
    (hb : MovingConfiguration b) (T : ℝ) : Integrand (L.flux (T := T) i a b) :=
  ((((Integrand.density.mul (L.vector_top i a T)).sub
    ((Integrand.current (i,a)).mul (memLp_top_const L.σ))).mul (moving_top T hb)).sub
      (Integrand.sum _ fun j => (pairing_integrand T i j hb).mul (L.matrix_top i a j T))).add
        (siteFlux_integrand (L.multiplier a) i hb T)

theorem generator_integrand {φ : SpaceTime N d → ℝ} (h : MovingConfiguration φ)
    (T : ℝ) : Integrand (L.generator (T := T) φ) :=
  (Integrand.density.mul (dt_top T h)).add
    (Integrand.sum _ fun i => Integrand.sum _ fun a =>
      L.flux_integrand i a (dx_moving h i a) T)

theorem generator_time (r : ℝ → ℝ) (v : Population N d T) (z : SpaceTime N d) :
    L.generator (fun z => r z.1) v z = v.p z * deriv r z.1 := by
  simp only [generator, dx_time]
  simp [flux, siteFlux, pairing, dx, jointPartial, dt]

end System

end JabinWang.Existence
