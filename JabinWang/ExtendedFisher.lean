import JabinWang.JointFisher

/-!
# The extended Fisher integral

Use division in the extended nonnegative reals. The integrand is zero
when both density and gradient vanish, and infinite if a nonzero gradient
occurs on the vacuum. Finiteness recovers exactly the vacuum convention
and integrability of the real quotient used in the entropy argument.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
  {p : Ω → ℝ} {g : Ω → E}

noncomputable def fisherIntegrand (p : ℝ) (g : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖g‖ ^ 2) / ENNReal.ofReal p

@[simp] theorem fisherIntegrand_zero (p : ℝ) : fisherIntegrand p (0 : E) = 0 := by
  simp [fisherIntegrand]

theorem fisherIntegrand_vacuum {g : E} (hg : g ≠ 0) : fisherIntegrand 0 g = ∞ := by
  rw [fisherIntegrand, ENNReal.ofReal_zero, ENNReal.div_zero]
  exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg))).ne'

theorem fisherIntegrand_ne_top {a : ℝ} {b : E} (ha : 0 ≤ a) :
    fisherIntegrand a b ≠ ∞ ↔ (a = 0 → b = 0) := by
  constructor
  · intro h hz
    by_contra hb
    exact h (hz.symm ▸ fisherIntegrand_vacuum hb)
  · intro h
    rcases ha.eq_or_lt with he | ht
    · simp [h he.symm]
    · exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr ht).ne'

theorem fisherIntegrand_toReal {a : ℝ} (ha : 0 ≤ a) (b : E) :
    (fisherIntegrand a b).toReal = ‖b‖ ^ 2 / a := by
  rw [fisherIntegrand, ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal ha]

theorem fisherIntegrand_measurable (hm : AEMeasurable p μ) (hg : AEStronglyMeasurable g μ) :
    AEMeasurable (fun x => fisherIntegrand (p x) (g x)) μ :=
  (hg.norm.aemeasurable.pow_const 2).ennreal_ofReal.div' hm.ennreal_ofReal

theorem fisher_finite_iff (hm : AEMeasurable p μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hg : AEStronglyMeasurable g μ) :
    (∫⁻ x, fisherIntegrand (p x) (g x) ∂μ) ≠ ∞ ↔
      (∀ᵐ x ∂μ, p x = 0 → g x = 0) ∧ Integrable (fun x => ‖g x‖ ^ 2 / p x) μ := by
  have hme := fisherIntegrand_measurable hm hg
  have he : (fun x => (fisherIntegrand (p x) (g x)).toReal) =ᵐ[μ]
      fun x => ‖g x‖ ^ 2 / p x := hp.mono fun x hx => fisherIntegrand_toReal hx _
  constructor
  · intro h
    refine ⟨?_, (integrable_toReal_of_lintegral_ne_top hme h).congr he⟩
    filter_upwards [ae_lt_top' hme h, hp] with x hx hp'
    exact (fisherIntegrand_ne_top hp').mp hx.ne
  · rintro ⟨hv, hi⟩
    refine (integrable_toReal_iff hme ?_).mp (hi.congr he.symm)
    filter_upwards [hp, hv] with x hx hv'
    exact (fisherIntegrand_ne_top hx).mpr hv'

theorem fisher_integral_toReal (hm : AEMeasurable p μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hg : AEStronglyMeasurable g μ) (h : (∫⁻ x, fisherIntegrand (p x) (g x) ∂μ) ≠ ∞) :
    (∫⁻ x, fisherIntegrand (p x) (g x) ∂μ).toReal = ∫ x, ‖g x‖ ^ 2 / p x ∂μ := by
  have hme := fisherIntegrand_measurable hm hg
  rw [← integral_toReal hme (ae_lt_top' hme h)]
  exact integral_congr_ae (hp.mono fun _ hx => fisherIntegrand_toReal hx _)

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {s : ℝ}

/-- The sum of extended Fisher integrals on the interval from zero to s. -/
noncomputable def totalFisher (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (s : ℝ) : ℝ≥0∞ :=
  ∑ i, ∫⁻ z, fisherIntegrand (ρ z.1 z.2) (w i z)
    ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d)

theorem totalFisher_finite_iff (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ᵐ z ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d),
      0 ≤ ρ z.1 z.2)
    (hw : ∀ i, AEStronglyMeasurable (w i)
      ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d))) :
    totalFisher ρ w s ≠ ∞ ↔ FisherData ρ w s := by
  rw [totalFisher, ENNReal.sum_ne_top]
  have h := fun i => fisher_finite_iff hm.aemeasurable hp (hw i)
  exact ⟨fun hf => ⟨hw, fun i => ((h i).mp (hf i (Finset.mem_univ i))).1,
    fun i => ((h i).mp (hf i (Finset.mem_univ i))).2⟩,
    fun hf i _ => (h i).mpr ⟨hf.vacuum i, hf.fisher i⟩⟩

theorem FisherData.totalFisher_toReal (h : FisherData ρ w s)
    (hm : Measurable (Function.uncurry ρ))
    (hp : ∀ᵐ z ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d),
      0 ≤ ρ z.1 z.2) :
    (totalFisher ρ w s).toReal = ∑ i, ∫ z, ‖w i z‖ ^ 2 / ρ z.1 z.2
      ∂(volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d) := by
  have hf := ENNReal.sum_ne_top.mp ((totalFisher_finite_iff hm hp h.measurable).mpr h)
  rw [totalFisher, ENNReal.toReal_sum hf]
  exact Finset.sum_congr rfl fun i hi => fisher_integral_toReal hm.aemeasurable hp
    (h.measurable i) (hf i hi)

end JabinWang
