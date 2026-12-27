import JabinWang.TensorTiltLower

/-!
# Turning a bounded statistic into a test of product laws
-/

namespace JabinWang

open MeasureTheory Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {p q g φ : X → ℝ} {a b c : ℝ} {k : ℕ}


/-- A bounded statistic centered under q sends q to the constant
density and p to a tilt. The transition density 1 + g(x)φ(y)
preserves mass and contracts the weighted L¹ distance. -/
theorem CenteredMode.statistic_comparison (h : CenteredMode μ φ)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hpm : ∫ x, p x ∂μ = 1) (hqm : ∫ x, q x ∂μ = 1)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (hpg : ∫ x, p x * g x ∂μ = a) (hqg : ∫ x, q x * g x ∂μ = 0) (u v : ℝ) :
    (∫ y, |u * tilt φ a y - v * 1| ∂μ) ≤ ∫ x, |u * p x - v * q x| ∂μ := by
  let D := fun x => u * p x - v * q x
  have hi : Integrable D μ := (hp.const_mul u).sub (hq.const_mul v)
  have ht : BoundedObservable g := ⟨hg, 1, hb⟩
  have hm : (∫ x, D x ∂μ) = u - v := by
    unfold D
    rw [integral_sub (hp.const_mul _) (hq.const_mul _), integral_const_mul,
      integral_const_mul, hpm, hqm, mul_one, mul_one]
  have hn : (∫ x, D x * g x ∂μ) = u * a := by
    simp only [D, sub_mul, mul_assoc]
    rw [integral_sub ((ht.weighted hp).const_mul _) ((ht.weighted hq).const_mul _),
      integral_const_mul, integral_const_mul, hpg, hqg, mul_zero, sub_zero]
  let M := ∫ x, |D x| ∂μ
  let B := ∫ x, |D x| * g x ∂μ
  have hx (y : X) : |u * tilt φ a y - v * 1| ≤ M + B * φ y := by
    have he : (∫ x, D x * (1 + g x * φ y) ∂μ) = u * tilt φ a y - v * 1 := by
      simp only [mul_add, mul_one, ← mul_assoc]
      rw [integral_add hi ((ht.weighted hi).mul_const _), integral_mul_const, hm, hn]
      unfold tilt
      ring
    have hf : (∫ x, |D x * (1 + g x * φ y)| ∂μ) = M + B * φ y := by
      have hz (x : X) : 0 ≤ 1 + g x * φ y := by
        have hxy : |g x * φ y| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (h.bound y)).trans (hb x)
        linarith only [(abs_le.mp hxy).1]
      simp only [abs_mul, abs_of_nonneg (hz _)]
      simp only [mul_add, mul_one, ← mul_assoc]
      rw [integral_add hi.abs ((ht.weighted hi.abs).mul_const _), integral_mul_const]
    rw [← he, ← hf]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := μ) (fun x => D x * (1 + g x * φ y))
  have hj : Integrable (fun y => |u * tilt φ a y - v * 1|) μ :=
    ((((h.tilted a).integrable μ).const_mul u).sub (integrable_const (v * 1))).abs
  have hy : Integrable (fun y => M + B * φ y) μ :=
    (integrable_const M).add ((h.observable.integrable μ).const_mul B)
  refine (integral_mono hj hy hx).trans_eq ?_
  rw [integral_add (integrable_const M) ((h.observable.integrable μ).const_mul B),
    integral_const_mul, h.mean, mul_zero, add_zero, integral_const, measureReal_univ_eq_one,
    one_smul]

theorem CenteredMode.tensor_statistic (h : CenteredMode μ φ) (hk : 0 < k)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hpm : ∫ x, p x ∂μ = 1) (hqm : ∫ x, q x ∂μ = 1)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (hpg : ∫ x, p x * g x ∂μ = a) (hqg : ∫ x, q x * g x ∂μ = 0) :
    min (√k * |a|) 1 / 4 ≤
      ∫ x, |productDensity k p x - productDensity k q x| ∂Measure.pi fun _ => μ := by
  have ht := tensor_l1_comparison ((h.tilted a).integrable μ) (integrable_const (1:ℝ))
    hp hq (h.statistic_comparison hp hq hpm hqm hg hb hpg hqg) k 1 1
  have hu : (∫ x, |productDensity k (tilt φ a) x - 1| ∂Measure.pi fun _ => μ) ≤
      ∫ x, |productDensity k p x - productDensity k q x| ∂Measure.pi fun _ => μ := by
    simpa [productDensity] using ht
  refine le_trans ?_ hu
  rcases lt_trichotomy a 0 with ha|ha|ha
  · have hn : CenteredMode μ (fun x => -φ x) :=
      ⟨h.measurable.neg, fun x => by rw [abs_neg]; exact h.bound x,
        by rw [integral_neg, h.mean, neg_zero], by simp only [neg_sq, h.second]⟩
    have he : tilt (fun x => -φ x) (-a) = tilt φ a := by funext x; simp [tilt]
    rw [abs_of_neg ha, ← he]
    exact hn.tensor_lower_all hk (neg_pos.mpr ha)
  · simp [ha, productDensity, tilt]
  · rw [abs_of_pos ha]
    exact h.tensor_lower_all hk ha

/-- A gap in any bounded statistic forces separation of independent
product laws. Only the one-particle expectations enter the estimate. -/
theorem CenteredMode.tensor_observation (h : CenteredMode μ φ) (hk : 0 < k)
    (hpm : ∫ x, p x ∂μ = 1) (hqm : ∫ x, q x ∂μ = 1) (hq₀ : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (hpg : ∫ x, p x * g x ∂μ = a) (hqg : ∫ x, q x * g x ∂μ = b) :
    min (√k * (|a - b| / 2)) 1 / 4 ≤
      ∫ x, |productDensity k p x - productDensity k q x| ∂Measure.pi fun _ => μ := by
  have hp := integrable_of_integral_eq_one hpm
  have hq := integrable_of_integral_eq_one hqm
  have hc : |b| ≤ 1 := by
    rw [← hqg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hq ?_).trans_eq hqm
    filter_upwards [hq₀] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
    exact mul_le_of_le_one_right hx (hb x)
  let G := fun x => (g x - b) / 2
  have hG (x : X) : |G x| ≤ 1 := by
    unfold G
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
      div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_sub (g x) b, hb x, hc]
  have hi : BoundedObservable g := ⟨hg, 1, hb⟩
  have he (r : X → ℝ) (hr : Integrable r μ) (hm : ∫ x, r x ∂μ = 1) :
      (∫ x, r x * G x ∂μ) = ((∫ x, r x * g x ∂μ) - b) / 2 := by
    simp only [G, ← mul_div_assoc, mul_sub]
    rw [integral_div, integral_sub (hi.weighted hr) (hr.mul_const _), integral_mul_const,
      hm, one_mul]
  rw [show |a - b| / 2 = |(a - b) / 2| by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]]
  exact h.tensor_statistic hk hp hq hpm hqm ((hg.sub measurable_const).div_const _) hG
    (by rw [he p hp hpm, hpg]) (by rw [he q hq hqm, hqg, sub_self, zero_div])

end JabinWang
