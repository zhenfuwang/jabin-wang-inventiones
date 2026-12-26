import JabinWang.ConfigurationActions

/-!
# Integrability of the regular current before the terminal time

Testing with the time factor `t - q` controls the current on every
shorter interval. On such an interval the reciprocal time factor is
bounded, so no separate measurability of the unweighted action is needed.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integrability of the regular drift current against smooth products
of a periodic spatial test and a time cutoff vanishing at the endpoint. -/
def TestedCurrent (ρ : ℝ → (Fin N → Cell d) → ℝ) (R : ReferenceEquation (Cell d) E)
    (e : Fin d → E) (t : ℝ) : Prop :=
  ∀ φ, JointPeriodicTest φ → ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η t = 0 →
    Integrable (fun z : ℝ × (Fin N → Cell d) => ρ z.1 z.2 *
      ((∑ i, ⟪R.lift i z, (configurationTest e φ).grad i z⟫) * η z.1))
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi fun _ => torusVolume d))

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {R : ReferenceEquation (Cell d) E}
  {e : Fin d → E} {t : ℝ}

/-- Recover the unweighted current action under the particle law at
almost every terminal time for each fixed configuration test. -/
theorem TestedCurrent.actions (h : TestedCurrent ρ R e t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (φ : (Fin N → Cell d) → ℝ) (hφ : JointPeriodicTest φ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (fun z => ∑ i, ⟪R.lift i z, (configurationTest e φ).grad i z⟫)
        (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) := by
  let ν := Measure.pi (fun _ : Fin N => torusVolume d)
  let A := fun z : ℝ × (Fin N → Cell d) => ∑ i, ⟪R.lift i z, (configurationTest e φ).grad i z⟫
  have ht := h φ hφ (fun q => t - q) (contDiff_const.sub contDiff_id) (sub_self t)
  rw [← restrict_Ico_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  let μ := (volume.restrict (Ioc 0 s)).prod ν
  have hi : Integrable (fun z => ρ z.1 z.2 * (A z * (t - z.1))) μ := by
    unfold μ
    rw [Measure.restrict_prod_eq_prod_univ] at ht ⊢
    exact ht.mono_measure (Measure.restrict_mono
      (prod_mono (Ioc_subset_Ioc_right hs.2.le) (Subset.refl _)) le_rfl)
  have hz : ∀ᵐ z ∂μ, z.1 ∈ Ioc 0 s :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hb : ∀ᵐ z ∂μ, ‖(t - z.1)⁻¹‖ ≤ (t - s)⁻¹ := by
    filter_upwards [hz] with z hzs
    rw [norm_inv, Real.norm_of_nonneg (sub_nonneg.mpr (hzs.2.trans hs.2.le))]
    exact inv_anti₀ (sub_pos.mpr hs.2) (sub_le_sub_left hzs.2 t)
  have hw : Measurable (fun z : ℝ × (Fin N → Cell d) => ENNReal.ofReal (ρ z.1 z.2)) :=
    hm.ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul' hw
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  refine (hi.bdd_mul' (measurable_const.sub measurable_fst).inv.aestronglyMeasurable hb).congr ?_
  filter_upwards [hz] with z hzs
  have hne := (sub_pos.mpr (hzs.2.trans_lt hs.2)).ne'
  simp only [ENNReal.toReal_ofReal (hp _ _), smul_eq_mul, A]
  field_simp

end JabinWang
