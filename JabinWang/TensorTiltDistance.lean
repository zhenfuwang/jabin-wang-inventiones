import JabinWang.TensorStatistic
import JabinWang.TensorDistance
import JabinWang.ProductAffinity

/-!
# Two-sided bounds for comparing two nonconstant product densities
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal

namespace CenteredMode

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a b : ℝ} {k N : ℕ}

omit [IsProbabilityMeasure μ] in
theorem tilt_floor (h : CenteredMode μ φ) (a : ℝ) (x : X) : 1 - |a| ≤ tilt φ a x := by
  have hb : |a * φ x| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h.bound x)
  unfold tilt
  linarith only [(abs_le.mp hb).1]

theorem tilt_entropy_gap (h : CenteredMode μ φ) (hN : 0 < N)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1/2) :
    particleKL μ (productDensity N (tilt φ a)) (tilt φ b) ≤
      ENNReal.ofReal (2 * (a-b)^2) := by
  have hp (x) : 0 ≤ tilt φ a x := (sub_nonneg.mpr ha).trans (h.tilt_floor a x)
  have hq (x) : 1/2 ≤ tilt φ b x := (by linarith only [hb] : 1/2 ≤ 1 - |b|).trans (h.tilt_floor b x)
  have hr (x) : 0 < tilt φ b x := lt_of_lt_of_le (by norm_num) (hq x)
  let D := fun x => (tilt φ a x - tilt φ b x)^2 / tilt φ b x
  have ht (x) : ‖D x‖ ≤ 2 * (a-b)^2 := by
    have hd : |tilt φ a x - tilt φ b x| ≤ |a-b| := by
      rw [tilt, tilt, add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (h.bound x)
    have hy := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs, sq_abs] at hy
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hr x).le), div_le_iff₀ (hr x)]
    nlinarith only [hy, mul_le_mul_of_nonneg_left (hq x) (sq_nonneg (a-b))]
  have hi : Integrable D μ := by
    refine (integrable_const (2 * (a-b)^2)).mono' ?_ (ae_of_all _ ht)
    exact ((((h.tilted a).measurable.sub (h.tilted b).measurable).pow_const 2).div
      (h.tilted b).measurable).aestronglyMeasurable
  refine (particleKL_tensor_le_pearson hN (ae_of_all _ hp) (ae_of_all _ hr)
    (h.tilt_mass a) (h.tilt_mass b) hi).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (integral_mono hi (integrable_const (2 * (a-b)^2)) (fun x =>
    (le_abs_self _).trans (ht x))).trans_eq ?_
  simp

/-- The distance detects the square-root scale until it is of order
one. The constants hold for all amplitudes with the stated bounds,
including signed amplitudes and the two endpoints of the range of a. -/
theorem tilt_distance_gap (h : CenteredMode μ φ) (hk : 0 < k) (hle : k ≤ N)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1/2) :
    let L := marginalError μ k (productDensity N (tilt φ a)) (tilt φ b)
    let D := min (√k * |a-b|) 1
    ENNReal.ofReal (D/16) ≤ L ∧ L ≤ ENNReal.ofReal (2 * D) := by
  intro L D
  have hN := hk.trans_le hle
  have hp (x) : 0 ≤ tilt φ a x := (sub_nonneg.mpr ha).trans (h.tilt_floor a x)
  have hr (x) : 0 < tilt φ b x :=
    lt_of_lt_of_le (by linarith only [hb] : 0 < 1 - |b|) (h.tilt_floor b x)
  have hm := h.tilt_mass a
  have hn := h.tilt_mass b
  have hq := ae_of_all (Measure.pi fun _ : Fin N => μ) (productDensity_nonneg N hp)
  have hi := integral_productDensity N hm
  constructor
  · refine le_trans ?_ (marginal_le_error (Fin.castLEEmb hle))
    rw [marginalDensity_product _ hm, eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm
        ((integrable_of_integral_eq_one (integral_productDensity k hm)).sub
          (integrable_of_integral_eq_one (integral_productDensity k hn)))]
    apply ENNReal.ofReal_le_ofReal
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    have he := h.tensor_observation hk hm hn (ae_of_all _ fun x => (hr x).le)
      h.measurable h.bound (h.tilt_test a) (h.tilt_test b)
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
    refine le_trans ?_ he
    unfold D
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact le_min (by linarith only [min_le_left (√k * |a-b|) 1])
      (by linarith only [min_le_right (√k * |a-b|) 1])
  · unfold D
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_min]
    refine le_min ?_ (by simpa using marginalError_le_two k hq hi (fun x => (hr x).le) hn)
    have he := (productDensity_exchangeable μ (tilt φ a) N).marginalError_le hk hq hi
      (measurable_productDensity N (h.tilted a).measurable) hr (h.tilted b).measurable hn
    refine he.trans ((ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left
      (h.tilt_entropy_gap hN ha hb) (by positivity)) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_)
    rw [show (2:ℝ≥0∞) * k * ENNReal.ofReal (2 * (a-b)^2) =
      ENNReal.ofReal ((2 * (√k * |a-b|))^2) by
        rw [mul_pow, mul_pow, sq_abs, sq_sqrt (Nat.cast_nonneg _),
          show (2:ℝ)^2 * (k * (a-b)^2) = 2 * k * (2 * (a-b)^2) by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]


end CenteredMode

end JabinWang
