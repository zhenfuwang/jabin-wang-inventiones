import JabinWang.MarginalTransport
import JabinWang.MarginalError

/-!
# Integrating product laws with almost everywhere nonnegative densities
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace BorelRows

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : X → ℝ}

/-- Work with the given density, even if the chosen representative is only
measurable with respect to the completion. -/
theorem integral_density (hr : ∀ᵐ x ∂μ, 0 ≤ r x) (hm : ∫ x, r x ∂μ = 1) (g : X → ℝ) :
    (∫ x, g x ∂lawOfDensity μ r) = ∫ x, r x * g x ∂μ := by
  have hme := (integrable_of_integral_eq_one hm).aemeasurable.ennreal_ofReal
  rw [lawOfDensity, integral_withDensity_eq_integral_toReal_smul₀ hme
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hr] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

theorem integrable_density (hr : ∀ᵐ x ∂μ, 0 ≤ r x) (hm : ∫ x, r x ∂μ = 1) (g : X → ℝ) :
    Integrable g (lawOfDensity μ r) ↔ Integrable (fun x => r x * g x) μ := by
  have hme := (integrable_of_integral_eq_one hm).aemeasurable.ennreal_ofReal
  rw [lawOfDensity, integrable_withDensity_iff_integrable_smul₀' hme
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hr] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

variable [IsProbabilityMeasure μ]

theorem nonneg_product (N : ℕ) (hr : ∀ᵐ x ∂μ, 0 ≤ r x) :
    ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ productDensity N r x := by
  have h (i : Fin N) : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => μ), 0 ≤ r (x i) :=
    (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae hr
  exact (ae_all_iff.mpr h).mono fun _ hx => Finset.prod_nonneg fun i _ => hx i

theorem law_product (N : ℕ) (hr : ∀ᵐ x ∂μ, 0 ≤ r x) (hm : ∫ x, r x ∂μ = 1) :
    lawOfDensity (Measure.pi fun _ => μ) (productDensity N r) =
      Measure.pi (fun _ : Fin N => lawOfDensity μ r) := by
  have hme := (integrable_of_integral_eq_one hm).aemeasurable
  let v := fun x => max (hme.mk r x) 0
  have he : r =ᵐ[μ] v := by
    filter_upwards [hr, hme.ae_eq_mk] with x hx h
    exact (max_eq_left hx).symm.trans (congrArg (max · 0) h)
  rw [lawOfDensity_congr (productDensity_congr N he), lawOfDensity_congr he]
  exact withDensity_productDensity N (fun _ => le_max_right _ _)
    (hme.measurable_mk.max measurable_const) ((integral_congr_ae he.symm).trans hm)

end BorelRows

end JabinWang
