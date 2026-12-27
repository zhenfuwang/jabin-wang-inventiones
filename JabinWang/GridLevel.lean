import JabinWang.GridLine

/-!
# A critical Sobolev estimate on the flat torus

The product estimate for coordinate integrals is applied with the
same nonnegative cost on each line. A test of height at least a on S
costs at least a times the volume of S to the power (d-1)/d.
-/

namespace JabinWang
open MeasureTheory Set Finset Real Function
open scoped ENNReal

variable {d : ℕ} {φ : Cell d → ℝ} {q a : ℝ}

theorem PeriodicTest.sobolev_power (h : PeriodicTest φ)
    (hq : Real.HolderConjugate (d : ℝ) q) :
    (∫⁻ x, (ENNReal.ofReal |φ x|) ^ q ∂torusVolume d) ≤
      (ENNReal.ofReal (∫ x, gridCost φ x ∂torusVolume d)) ^ q := by
  let m := (volume : Measure ℝ).restrict (Ico 0 1)
  have ht : torusVolume d = Measure.pi (fun _ : Fin d => m) :=
    Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Ico 0 1)
  have hq' : Real.HolderConjugate (Fintype.card (Fin d) : ℝ) q := by simpa
  let F := fun x => ENNReal.ofReal (gridCost φ x)
  have hf : Measurable F := h.gridCost_continuous.measurable.ennreal_ofReal
  have hprod := lintegral_prod_lintegral_pow_le (fun _ : Fin d => m) hq' hf
  rw [← ht, Fintype.card_fin] at hprod
  rw [ofReal_integral_eq_lintegral_ofReal h.gridCost_integrable
    (ae_of_all _ (gridCost_nonneg φ))]
  refine le_trans ?_ hprod
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin d =>
    (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1)))] with x hx
  have hd := hq.lt
  have hr : 0 < 1 / ((d : ℝ) - 1) := div_pos zero_lt_one (sub_pos.mpr hd)
  have he : (ENNReal.ofReal |φ x|) ^ q =
      ∏ _j : Fin d, (ENNReal.ofReal |φ x|) ^ (1 / ((d : ℝ) - 1)) := by
    rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, hq.conjugate_eq]
    congr 1
    ring
  rw [he]
  refine Finset.prod_le_prod' fun j _ => (ENNReal.rpow_le_rpow_iff hr).mpr ?_
  have hi : IntegrableOn (fun t => gridCost φ (update x j t)) (Ico 0 1) :=
    ((h.gridCost_continuous.comp (contDiff_update (𝕜 := ℝ) 1 x j).continuous).integrableOn_Icc).mono_set
      Ico_subset_Icc_self
  exact (ENNReal.ofReal_le_ofReal (h.grid_line j (hx j trivial))).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => gridCost_nonneg _ _))

theorem PeriodicTest.level_cost (h : PeriodicTest φ) (hq : Real.HolderConjugate (d : ℝ) q)
    {S : Set (Cell d)} (hS : MeasurableSet S) (ha : 0 ≤ a) (hb : ∀ x ∈ S, a ≤ |φ x|) :
    a * (torusVolume d).real S ^ q⁻¹ ≤
      (∫ x, |φ x| ∂torusVolume d) + testVariation φ := by
  have hp := hq.symm.pos
  have ht : (ENNReal.ofReal a) ^ q * torusVolume d S ≤
      (ENNReal.ofReal (∫ x, gridCost φ x ∂torusVolume d)) ^ q := by
    rw [← setLIntegral_const]
    refine le_trans ?_ (h.sobolev_power hq)
    refine le_trans ?_ (lintegral_mono' (show (torusVolume d).restrict S ≤ torusVolume d from Measure.restrict_le_self) (le_refl _))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    exact (ENNReal.rpow_le_rpow_iff hp).mpr (ENNReal.ofReal_le_ofReal (hb x hx))
  have hh := (ENNReal.rpow_le_rpow_iff (inv_pos.mpr hp)).mpr ht
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hp).le,
    ENNReal.rpow_rpow_inv hp.ne', ENNReal.rpow_rpow_inv hp.ne'] at hh
  have he := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg (gridCost_nonneg φ)), h.gridCost_integral] at he
  exact he

end JabinWang
