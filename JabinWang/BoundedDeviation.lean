import JabinWang.Deviation
import JabinWang.ParticlePinsker

/-!
# A direct entropy bound for essentially bounded population interactions
-/

namespace JabinWang
open MeasureTheory InformationTheory Finset Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}
  {p g : X → ℝ} {K : X → X → ℝ} {B : ℝ}

variable {φ : X → ℝ}

theorem lawGap_sq_le (hD : klDiv ν μ ≠ ∞) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    lawGap ν μ φ ^ 2 ≤ 2 * (klDiv ν μ).toReal := by
  obtain ⟨p,hm,hp,hf,he,hkl⟩ := finiteKL_density hD
  have he' : (∫ x, φ x ∂ν) = ∫ x, p x * φ x ∂μ := by
    rw [← he,lawOfDensity,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]
  rw [lawGap,he',← hkl,(absoluteKL_formula hf.nonneg hf.mass).2]
  apply test_gap_sq_le hf.mass hφ hb
  intro ψ hψ
  exact entropy_variational hf.nonneg hf.mass hf.finite (hψ.weighted hf.integrable)
    (hψ.exponential.integrable μ)

theorem lawGap_abs_le (hD : klDiv ν μ ≠ ∞) (hφ : Measurable φ)
    (hB : 0 ≤ B) (hb : ∀ x, |φ x| ≤ B) :
    |lawGap ν μ φ| ≤ B * Real.sqrt (2 * (klDiv ν μ).toReal) := by
  rcases hB.eq_or_lt with he | hp
  · subst B
    have hz : φ = fun _ => 0 := funext fun x => abs_nonpos_iff.mp (hb x)
    simp [lawGap,hz]
  have ht := lawGap_sq_le hD (hφ.div_const B) (fun x => by
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact hb x)
  have hv := Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact ht :
    |lawGap ν μ (fun x => φ x / B)| ^ 2 ≤ 2 * (klDiv ν μ).toReal)
  rw [lawGap,integral_div,integral_div,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hv
  rw [mul_comm]
  exact hv


theorem lawGap_abs_le_ae (hD : klDiv ν μ ≠ ∞) (hφ : Measurable φ)
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |φ x| ≤ B) :
    |lawGap ν μ φ| ≤ B * Real.sqrt (2 * (klDiv ν μ).toReal) := by
  let f (x : X) := if |φ x| ≤ B then φ x else 0
  have hm : Measurable f := Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp hφ) measurable_const) hφ measurable_const
  have h : ∀ x, |f x| ≤ B := by
    intro x
    unfold f
    split
    · assumption
    exact abs_zero.trans_le hB
  have he : f =ᵐ[μ] φ := hb.mono fun _ hx => if_pos hx
  have he' : f =ᵐ[ν] φ := (klDiv_ne_top_iff.mp hD).1.ae_le he
  simpa only [lawGap,integral_congr_ae he,integral_congr_ae he'] using lawGap_abs_le hD hm hB h

/-- Two applications of Pinsker give the coefficient 2B. Here the
essential bound only concerns the product law. -/
theorem bounded_interaction_entropy (hK : Measurable (Function.uncurry K))
    (hc : DoubleCentered μ K) (hB : 0 ≤ B)
    (hb : ∀ᵐ z ∂μ.prod μ, |Function.uncurry K z| ≤ B)
    (hD : klDiv ν μ ≠ ∞) :
    |populationInteraction ν K| ≤ 2 * B * (klDiv ν μ).toReal := by
  have ha := (klDiv_ne_top_iff.mp hD).1
  have hi (ρ : Measure X) [IsProbabilityMeasure ρ] (ha' : ρ ≪ μ) :
      Integrable (Function.uncurry K) (ρ.prod ν) :=
    Integrable.of_bound hK.aestronglyMeasurable B ((ha'.prod ha).ae_le hb)
  rw [populationInteraction_cancel hc (hi ν ha) (hi μ (Measure.AbsolutelyContinuous.rfl))]
  have hm : Measurable (fun x => lawGap ν μ (K x)) :=
    (hK.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.sub
      (hK.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hh : ∀ᵐ x ∂μ, |lawGap ν μ (K x)| ≤ B * Real.sqrt (2 * (klDiv ν μ).toReal) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hb] with x hx
    exact lawGap_abs_le_ae hD (hK.comp measurable_prodMk_left) hB hx
  refine (lawGap_abs_le_ae hD hm (by positivity) hh).trans_eq ?_
  rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)]
  ring

variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hB : 0 ≤ B) (hb : ∀ᵐ z ∂μ.prod μ, |Function.uncurry K z| ≤ B)

include hK hc hB hb

theorem bounded_deviation_lower (hD : klDiv ν μ ≠ ∞) :
    (((1 - 2 * B) * (klDiv ν μ).toReal : ℝ) : EReal) ≤ deviationFunctional μ K ν := by
  rw [deviationFunctional_finite hD,EReal.coe_le_coe_iff]
  have h := bounded_interaction_entropy hK hc hB hb hD
  linarith [(le_abs_self _).trans h]

theorem bounded_deviation_self : deviationFunctional μ K μ = 0 := by
  have hu := bounded_interaction_entropy (ν := μ) hK hc hB hb (by simp)
  have hz : populationInteraction μ K = 0 := abs_nonpos_iff.mp (by simpa using hu)
  simp [deviationFunctional,hz]

theorem bounded_deviation_minimum (hs : B ≤ 1 / 2) : deviationInfimum μ K = 0 := by
  refine le_antisymm (iInf₂_le_of_le μ (inferInstance : IsProbabilityMeasure μ)
    (bounded_deviation_self hK hc hB hb).le) ?_
  refine le_iInf₂ fun ν hν => ?_
  by_cases hD : klDiv ν μ = ∞
  · rw [deviationFunctional_infinite hD]
    exact le_top
  exact (EReal.coe_nonneg.mpr (mul_nonneg (by linarith : 0 ≤ 1 - 2 * B)
    ENNReal.toReal_nonneg)).trans (bounded_deviation_lower hK hc hB hb hD)

theorem bounded_deviation_eq_zero_iff (hs : B < 1 / 2) :
    deviationFunctional μ K ν = 0 ↔ ν = μ := by
  refine ⟨?_,fun h => by rw [h,bounded_deviation_self hK hc hB hb]⟩
  intro hz
  by_contra hne
  by_cases hD : klDiv ν μ = ∞
  · rw [deviationFunctional_infinite hD] at hz
    exact (EReal.coe_lt_top 0).ne' hz
  have hh : 0 < (klDiv ν μ).toReal :=
    ENNReal.toReal_pos (mt klDiv_eq_zero_iff.mp hne) hD
  exact ((EReal.coe_pos.mpr (mul_pos (by linarith : 0 < 1 - 2 * B) hh)).trans_le
    (bounded_deviation_lower hK hc hB hb hD)).ne' hz

end JabinWang
