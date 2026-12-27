import JabinWang.ExistenceLaw
import JabinWang.ExistenceGradient

/-!
# Test derivatives as densities with respect to the particle law
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {v : Population N d T} {b : SpaceTime N d → ℝ}

/-- The derivative of the product of a test and the density, divided by
the density. It is set to zero on the vacuum. -/
noncomputable def quotient (i : Fin N) (j : Fin d) (b : SpaceTime N d → ℝ)
    (v : Population N d T) (z : SpaceTime N d) := pairing i j b v z / v.p z

theorem quotient_mul (hv : v.FiniteCost) (hs : s ≤ T) (i : Fin N) (j : Fin d)
    (b : SpaceTime N d → ℝ) :
    ∀ᵐ z ∂region N d s, v.p z * quotient i j b v z = pairing i j b v z := by
  filter_upwards [ae_mono (region_le N d hs) (hv.vacuum (i,j))] with z hz
  by_cases he : v.p z = 0
  · simp [pairing, he, hz he]
  exact mul_div_cancel₀ _ he

theorem quotient_integrable (hv : v.FiniteCost) (hs : s ≤ T)
    (i : Fin N) (j : Fin d) (hb : MovingConfiguration b) :
    Integrable (quotient i j b v) (law v s) := by
  rw [integrable_law]
  exact (((pairing_integrand T i j hb).integrable v).mono_measure
    (region_le N d hs)).congr (EventuallyEq.symm (quotient_mul hv hs i j b))

theorem quotient_integral (hv : v.FiniteCost) (hs : s ≤ T) (i : Fin N) (j : Fin d)
    (b g : SpaceTime N d → ℝ) :
    (∫ z, quotient i j b v z * g z ∂law v s) =
      ∫ z, pairing i j b v z * g z ∂region N d s := by
  rw [integral_law]
  refine integral_congr_ae ?_
  filter_upwards [quotient_mul hv hs i j b] with z hz
  rw [← mul_assoc, hz]

end JabinWang.Existence
