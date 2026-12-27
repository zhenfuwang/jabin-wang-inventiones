import JabinWang.ExistenceProduct
import JabinWang.ExistenceLaw
import JabinWang.ExistenceTest
import JabinWang.ExistenceRecovery
import JabinWang.ExistenceGradient
import JabinWang.WeakTimeBalance

/-!
# Restricting the weak gradient to shorter time intervals
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {v : Population N d T} {b : SpaceTime N d → ℝ}

theorem Gradient.slices (h : Gradient v) (i : Fin N) (j : Fin d) (hb : MovingConfiguration b) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), slice (base N d) (pairing i j b v) t = 0 := by
  have hi := (pairing_integrand T i j hb).integrable v
  have hg : IntegrableOn (slice (base N d) (pairing i j b v)) (Ioc 0 T) := hi.integral_prod_left
  have hz : IntegrableOn (fun _ => (0 : ℝ)) (Ioc 0 T) := integrable_const _
  apply ae_eq_of_integral_contDiff_smul_eq hg.locallyIntegrable hz.locallyIntegrable
  intro a ha _
  have hc : MovingConfiguration (fun z : SpaceTime N d => a z.1) :=
    ⟨ha.comp contDiff_fst, fun _ _ _ => rfl⟩
  have he (z) : pairing i j (fun z => b z * a z.1) v z = pairing i j b v z * a z.1 := by
    unfold pairing
    rw [dx_mul hb hc, dx_time]
    ring
  have ht := h i j _ (moving_mul hb hc)
  simp only [he, integral_time_mul hi ha.continuous] at ht
  simpa only [smul_eq_mul, mul_zero, integral_zero, mul_comm] using ht

theorem Gradient.prefix (h : Gradient v) (hs : s ≤ T)
    (i : Fin N) (j : Fin d) (hb : MovingConfiguration b) :
    (∫ z, pairing i j b v z ∂region N d s) = 0 := by
  have hi := ((pairing_integrand T i j hb).integrable v).mono_measure (region_le N d hs)
  rw [integral_prod _ hi]
  exact integral_eq_zero_of_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hs) (h.slices i j hb))

end JabinWang.Existence
