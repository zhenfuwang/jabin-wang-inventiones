import JabinWang.TensorLower
import JabinWang.TensorComparison

/-!
# A product lower bound for every amplitude
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {p q r s : X → ℝ} {k : ℕ}

open Real

variable {φ : X → ℝ} {a b : ℝ}

theorem CenteredMode.tilt_comparison (h : CenteredMode μ φ) (ha : 0 < a)
    (hb : 0 ≤ b) (hle : b ≤ a) (u v : ℝ) :
    (∫ x, |u * tilt φ b x - v| ∂μ) ≤ ∫ x, |u * tilt φ a x - v| ∂μ := by
  have hi (t : ℝ) : Integrable (fun x => u * tilt φ t x - v) μ :=
    (((h.tilted t).integrable μ).const_mul u).sub (integrable_const v)
  have hc : |u - v| ≤ ∫ x, |u * tilt φ a x - v| ∂μ := by
    have ht := norm_integral_le_integral_norm (μ := μ) (fun x => u * tilt φ a x - v)
    rw [integral_sub (((h.tilted a).integrable μ).const_mul u) (integrable_const v),
      integral_const_mul, h.tilt_mass] at ht
    simpa only [Real.norm_eq_abs, mul_one, integral_const, measureReal_univ_eq_one, one_smul] using ht
  have hp (x : X) :
      a * |u * tilt φ b x - v| ≤ b * |u * tilt φ a x - v| + (a-b) * |u-v| := by
    have he : a * (u * tilt φ b x - v) =
        b * (u * tilt φ a x - v) + (a-b) * (u-v) := by unfold tilt; ring
    have ht := (congrArg abs he).le.trans (abs_add_le _ _)
    simpa only [abs_mul, abs_of_pos ha, abs_of_nonneg hb,
      abs_of_nonneg (sub_nonneg.mpr hle)] using ht
  have he := integral_mono ((hi b).abs.const_mul a)
    (((hi a).abs.const_mul b).add (integrable_const _)) hp
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_add ((hi a).abs.const_mul b) (integrable_const _),
    integral_const_mul] at he
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at he
  exact le_of_mul_le_mul_left (by
    linarith only [he, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hle)]) ha

/-- The linear response bound persists until the distance reaches a
fixed positive level. No smallness condition on the product is needed. -/
theorem CenteredMode.tensor_lower_all (h : CenteredMode μ φ) (hk : 0 < k) (ha : 0 < a) :
    min (√k * a) 1 / 4 ≤ ∫ x, |productDensity k (tilt φ a) x - 1| ∂Measure.pi fun _ => μ := by
  let b := min a (1 / √k)
  have hs : 0 < √k := by positivity
  have hb : 0 < b := lt_min ha (by positivity)
  have hc : b ≤ 1 / √k := min_le_right _ _
  have hd : b ≤ 1 := hc.trans
    (div_le_one_of_le₀ (one_le_sqrt.mpr (by exact_mod_cast hk)) hs.le)
  have he : √k * b ≤ 1 := by simpa [hs.ne'] using mul_le_mul_of_nonneg_left hc hs.le
  have hf : k * b ^ 2 ≤ 1 := by
    simpa only [mul_pow, sq_sqrt (Nat.cast_nonneg _), one_pow] using
      pow_le_pow_left₀ (mul_pos hs hb).le he 2
  have hg : √k * b = min (√k * a) 1 := by
    unfold b
    rw [mul_min_of_nonneg _ _ hs.le, mul_one_div, div_self hs.ne']
  rw [← hg]
  refine (h.tensor_lower hk hb hd hf).trans ?_
  have hu := tensor_l1_comparison ((h.tilted b).integrable μ) (integrable_const (1:ℝ))
    ((h.tilted a).integrable μ) (integrable_const (1:ℝ))
    (fun u v => by simpa only [mul_one] using h.tilt_comparison ha hb.le (min_le_left _ _) u v)
    k 1 1
  simpa [productDensity] using hu

end JabinWang
