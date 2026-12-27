import JabinWang.FunctionDissipation

/-!
# Integrating empirical observables over an initial time interval

The spacetime law can be disintegrated using the original density,
even if it has exceptional time slices. In particular the expectation
of an absolute value can be estimated before proving integrability
on the full time interval.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {t s : ℝ}
  {g : ℝ × (Fin N → Cell d) → ℝ}

namespace ProbabilityData

theorem spacetime_mass (h : ProbabilityData ρ t) (hs : s ≤ t) :
    particleLaw (Measure.pi fun _ => torusVolume d) ρ s univ = ENNReal.ofReal s := by
  obtain ⟨_, hv, hp, hn⟩ := h.version
  rw [hv.law hs]
  exact particleLaw_mass hv.measurable' hp (fun u _ => hn u)

theorem spacetime_finite (h : ProbabilityData ρ t) (hs : s ≤ t) :
    IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) :=
  ⟨by rw [h.spacetime_mass hs]; exact ENNReal.ofReal_lt_top⟩

theorem spacetime_integrable (h : ProbabilityData ρ t) (hs : s ≤ t) :
    Integrable g (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) ↔
      Integrable (fun z => ρ z.1 z.2 * g z)
        ((volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ => torusVolume d)) := by
  have hm : Measurable (fun z : ℝ × (Fin N → Cell d) => ENNReal.ofReal (ρ z.1 z.2)) :=
    h.measurable.ennreal_ofReal
  rw [particleLaw, integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [h.nonneg_prefix hs] with z hz
  simp only [ENNReal.toReal_ofReal hz, smul_eq_mul]

theorem spacetime_integral (h : ProbabilityData ρ t) (hs : s ∈ Icc 0 t)
    (hi : Integrable g (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    (∫ z, g z ∂particleLaw m ρ s) = (∫ q in (0 : ℝ)..s, ∫ x, ρ q x * g (q, x) ∂m) ∧
      IntervalIntegrable (fun q => ∫ x, ρ q x * g (q, x) ∂m) volume 0 s := by
  intro m
  have hv := (h.spacetime_integrable hs.2).mp hi
  rw [intervalIntegral.integral_of_le hs.1, intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
  refine ⟨?_, hv.integral_prod_left⟩
  have hm : Measurable (fun z : ℝ × (Fin N → Cell d) => ENNReal.ofReal (ρ z.1 z.2)) :=
    h.measurable.ennreal_ofReal
  rw [particleLaw, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans (integral_congr_ae ?_) (integral_prod _ hv)
  filter_upwards [h.nonneg_prefix hs.2] with z hz
  simp only [ENNReal.toReal_ofReal hz, smul_eq_mul]

theorem spacetime_of_bound {b : ℝ → ℝ} (h : ProbabilityData ρ t) (ht : 0 ≤ t)
    (hm : Measurable g) (hb : IntervalIntegrable b volume 0 t)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t),
      Integrable (fun x => ρ q x * g (q, x)) (Measure.pi fun _ => torusVolume d) ∧
      (∫ x, ρ q x * |g (q, x)| ∂Measure.pi fun _ => torusVolume d) ≤ b q) :
    Integrable g (particleLaw (Measure.pi fun _ => torusVolume d) ρ t) := by
  have hm' : Measurable (fun z : ℝ × (Fin N → Cell d) => ρ z.1 z.2 * g z) := h.measurable.mul hm
  rw [h.spacetime_integrable le_rfl, integrable_prod_iff hm'.aestronglyMeasurable,
    restrict_Ioc_eq_restrict_Icc]
  refine ⟨hs.mono fun _ hq => hq.1, ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hb
  refine hb.mono' hm'.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [h.probability, hs] with q hq hu
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hu.2
  filter_upwards [hq.1] with x hx
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hx]

end ProbabilityData
end JabinWang
