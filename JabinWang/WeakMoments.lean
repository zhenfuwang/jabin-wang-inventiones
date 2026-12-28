import JabinWang.WeakDistribution

/-!
# Real weak tails under moments, projections and changes of power
-/

namespace JabinWang
open MeasureTheory Real Set
open scoped ENNReal

namespace WeakTail

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {f : X → ℝ} {p q B A : ℝ}

theorem comp (h : WeakTail μ p f B) {r : Y → X} (hr : MeasurePreserving r ν μ) :
    WeakTail ν p (f ∘ r) B := by
  refine ⟨h.pos,h.measurable.comp hr.measurable,fun t ht => ?_⟩
  have hs : MeasurableSet {x | t ≤ |f x|} := measurableSet_le (measurable_const (a := t))
    (continuous_abs.measurable.comp h.measurable)
  change ν.real (r ⁻¹' {x | t ≤ |f x|}) ≤ _
  rw [Measure.real,hr.measure_preimage hs.nullMeasurableSet]
  exact h.tail t ht

theorem mono (h : WeakTail μ p f B) (hp : 0 ≤ p) (he : B ≤ A) :
    WeakTail μ p f A := by
  refine ⟨h.pos.trans_le he,h.measurable,fun t ht => ?_⟩
  exact (h.tail t ht).trans (rpow_le_rpow (div_nonneg h.pos.le ht.le)
    (div_le_div_of_nonneg_right he ht.le) hp)

theorem lower [IsProbabilityMeasure μ] (h : WeakTail μ p f B)
    (hq : 0 ≤ q) (he : q ≤ p) : WeakTail μ q f B := by
  refine ⟨h.pos,h.measurable,fun t ht => ?_⟩
  rcases le_total t B with h'|h'
  · exact (measureReal_mono (subset_univ _)).trans
      (measureReal_univ_eq_one.le.trans (one_le_rpow ((one_le_div ht).mpr h') hq))
  exact (h.tail t ht).trans (rpow_le_rpow_of_exponent_ge (div_pos h.pos ht)
    ((div_le_one ht).mpr h') he)

theorem power [IsFiniteMeasure μ] (h : WeakTail μ p f B) (hq : 0 < q) :
    WeakTail μ (p / q) (fun x => |f x| ^ q) (B ^ q) := by
  refine ⟨rpow_pos_of_pos h.pos _,(continuous_abs.measurable.comp h.measurable).pow_const _,
    fun t ht => ?_⟩
  let u := t ^ q⁻¹
  have hu : 0 < u := rpow_pos_of_pos ht _
  have he : u ^ q = t := by
    unfold u
    rw [← rpow_mul ht.le,inv_mul_cancel₀ hq.ne',rpow_one]
  have hsub : {x | t ≤ |(|f x| ^ q)|} ⊆ {x | u ≤ |f x|} := by
    intro x hx
    change t ≤ |(|f x| ^ q)| at hx
    rw [abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),← he] at hx
    exact (rpow_le_rpow_iff hu.le (abs_nonneg _) hq).mp hx
  refine (measureReal_mono hsub).trans ((h.tail u hu).trans_eq ?_)
  rw [← he,← div_rpow h.pos.le hu.le,← rpow_mul (div_pos h.pos hu).le,
    mul_div_cancel₀ _ hq.ne']

variable [IsFiniteMeasure μ]

theorem of_moment (hp : 0 < p) (hB : 0 < B) (hf : Measurable f)
    (hi : Integrable (fun x => ‖f x‖ ^ p) μ) (hb : (∫ x, ‖f x‖ ^ p ∂μ) ≤ B ^ p) :
    WeakTail μ p f B := by
  refine ⟨hB,hf,fun t ht => ?_⟩
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => rpow_nonneg (norm_nonneg (f x)) p) hi (t ^ p)
  rw [div_rpow hB.le ht.le,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)).trans (hm.trans hb)
  exact fun _ hx => rpow_le_rpow ht.le hx hp.le

theorem of_memLp (hp : 1 ≤ p) (hf : Measurable f) (hi : MemLp f (ENNReal.ofReal p) μ) :
    ∃ B, WeakTail μ p f B := by
  have hp' := zero_lt_one.trans_le hp
  have hx := (integrable_norm_rpow_iff hi.1 (ENNReal.ofReal_pos.mpr hp').ne'
    ENNReal.ofReal_ne_top).mpr hi
  rw [ENNReal.toReal_ofReal hp'.le] at hx
  let B := max 1 (∫ x, ‖f x‖ ^ p ∂μ)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,of_moment hp' (zero_lt_one.trans_le hB) hf hx ?_⟩
  have h := Real.rpow_le_rpow_of_exponent_le hB hp
  rw [Real.rpow_one] at h
  exact (le_max_right _ _).trans h

end WeakTail

end JabinWang
