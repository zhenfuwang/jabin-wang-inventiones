import JabinWang.ShearSource
import JabinWang.EntropyDual

/-!
# Comparison with power moments and passage through the pole
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}
theorem radius_regular (hm : 0 < m) :
    ∀ᵐ y ∂torusVolume m, y ∈ testCell m ∧ 0 < radius y :=
  (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)).and (radius_pos hm)

theorem power_mono {y : Cell m} (hp : 0 < radius y) (hab : a ≤ b) :
    power a y ≤ power b y :=
  rpow_le_rpow_of_exponent_ge hp ((radius_le y).trans (by norm_num)) (neg_le_neg hab)

theorem power_twice (s : ℝ) (y : Cell m) :
    power (2 * s) y = (radius y ^ 2) ^ (-s) := by
  rw [power,← mul_neg,rpow_mul (radius_nonneg _),rpow_two]

theorem barrier_le (hδ : 0 ≤ δ) (hs : 0 ≤ s) {y : Cell m} (hy : y ∈ testCell m)
    (hp : 0 < radius y) : barrier δ s y ≤ power (2 * s) y := by
  rw [power_twice]
  exact rpow_le_rpow_of_nonpos (sq_pos_of_pos hp)
    ((square_lower hy).trans (le_add_of_nonneg_left hδ)) (neg_nonpos.mpr hs)

theorem power_le (hm : 0 < m) (hs : 0 ≤ s) {y : Cell m} (hy : y ∈ testCell m)
    (hp : 0 < radius y) :
    power (2 * s) y ≤ distanceFactor m ^ s * barrier 0 s y := by
  have hc := factor_pos hm
  have hu := rpow_le_rpow_of_nonpos ((sq_pos_of_pos hp).trans_le (square_lower hy))
    (square_upper hy) (neg_nonpos.mpr hs)
  rw [mul_rpow hc.le (sq_nonneg _),rpow_neg hc.le,inv_mul_le_iff₀ (rpow_pos_of_pos hc _)] at hu
  simpa only [power_twice,barrier,shifted,zero_add] using hu

def stepSize (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem stepSize_mem (n : ℕ) : stepSize n ∈ Ioc (0 : ℝ) 1 :=
  ⟨by unfold stepSize; positivity, div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))⟩

theorem barrier_limit (s : ℝ) {y : Cell m} (hy : y ∈ testCell m) (hp : 0 < radius y) :
    Tendsto (fun n => barrier (stepSize n) s y) atTop (𝓝 (barrier 0 s y)) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.add_const (square y)).rpow_const
    (Or.inl (by rw [zero_add]; exact ((sq_pos_of_pos hp).trans_le (square_lower hy)).ne'))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Cell m} {p : X → ℝ}

/-- Regularize only the observable. This version works both for a
weighted initial density and for a space-time probability current. -/
theorem barrier_fatou (hm : 0 < m) (hs : 0 ≤ s) (hf : Measurable f)
    (ha : ∀ᵐ x ∂μ, f x ∈ testCell m ∧ 0 < radius (f x))
    (hp : Measurable p) (hn : ∀ᵐ x ∂μ, 0 ≤ p x) {B : ℝ}
    (h : ∀ δ ∈ Ioc (0:ℝ) 1, Integrable (fun x => p x * barrier δ s (f x)) μ ∧
      (∫ x, p x * barrier δ s (f x) ∂μ) ≤ B) :
    Integrable (fun x => p x * power (2 * s) (f x)) μ ∧
      (∫ x, p x * power (2 * s) (f x) ∂μ) ≤ distanceFactor m ^ s * B := by
  have hc := rpow_pos_of_pos (factor_pos hm) s
  let F := fun (n : ℕ) (x : X) => p x * barrier (stepSize n) s (f x)
  have hv := fatou_bound (F := F) (ν := μ)
    (g := fun x => p x * barrier 0 s (f x)) (B := B)
    (fun n => (h _ (stepSize_mem n)).1)
    (fun n => hn.mono fun x hx => mul_nonneg hx (barrier_pos (stepSize_mem n).1 s _).le)
    (hp.mul ((((shifted_test m 0).1.continuous.measurable.comp hf).pow_const (-s))))
    (ha.mono fun x hx => (barrier_limit s hx.1 hx.2).const_mul (p x))
    (fun n => (h _ (stepSize_mem n)).2)
  have he : ∀ᵐ x ∂μ, p x * power (2 * s) (f x) ≤
      distanceFactor m ^ s * (p x * barrier 0 s (f x)) := by
    filter_upwards [ha,hn] with x hx hx'
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (power_le hm hs hx.1 hx.2) hx'
  have hu := hv.1.const_mul (distanceFactor m ^ s)
  have hi : Integrable (fun x => p x * power (2 * s) (f x)) μ := by
    refine hu.mono' (hp.mul ((power_measurable m _).comp hf)).aestronglyMeasurable ?_
    filter_upwards [he,hn] with x hx hx'
    rw [Real.norm_of_nonneg (mul_nonneg hx' (power_nonneg _ _))]
    exact hx
  refine ⟨hi,(integral_mono_ae hi hu he).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hv.2 hc.le

end

end Shear

end JabinWang
