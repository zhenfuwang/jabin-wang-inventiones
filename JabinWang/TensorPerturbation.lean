import JabinWang.TensorMoment
import JabinWang.Pearson

/-!
# A perturbation of a product law in one bounded mode

For p = 1 + a φ, the observation sum has mean k a/2 under the
perturbed law. Its second moment under the original law is k/2.
The density error has second moment (1 + a²/2)^k - 1.
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a : ℝ} {k : ℕ}

noncomputable def tilt (φ : X → ℝ) (a : ℝ) (x : X) := 1 + a * φ x

namespace CenteredMode

omit [IsProbabilityMeasure μ] in
theorem tilt_nonneg (h : CenteredMode μ φ) (ha : 0 ≤ a) (ha' : a ≤ 1) (x : X) :
    0 ≤ tilt φ a x := by
  unfold tilt
  nlinarith [(abs_le.mp (h.bound x)).1]

omit [IsProbabilityMeasure μ] in
theorem tilted (h : CenteredMode μ φ) (a : ℝ) : BoundedObservable (tilt φ a) := by
  refine ⟨measurable_const.add (h.measurable.const_mul a), 1 + |a|, fun x => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (h.bound x))

theorem tilt_mass (h : CenteredMode μ φ) (a : ℝ) : ∫ x, tilt φ a x ∂μ = 1 := by
  unfold tilt
  rw [integral_add (integrable_const _) ((h.observable.integrable μ).const_mul a),
    integral_const_mul, h.mean]
  simp

theorem tilt_test (h : CenteredMode μ φ) (a : ℝ) :
    (∫ x, tilt φ a x * φ x ∂μ) = a / 2 := by
  simp only [tilt, add_mul, one_mul, mul_assoc, ← sq]
  rw [integral_add (h.observable.integrable μ) (((h.observable.pow 2).integrable μ).const_mul a),
    integral_const_mul, h.mean, h.second]
  ring

theorem tilt_variance (h : CenteredMode μ φ) (a : ℝ) :
    (∫ x, tilt φ a x ^ 2 ∂μ) = 1 + a ^ 2 / 2 := by
  have he (x) : tilt φ a x ^ 2 = tilt φ a x + a * (tilt φ a x * φ x) := by
    unfold tilt
    ring
  simp_rw [he]
  rw [integral_add ((h.tilted a).integrable μ)
    ((h.observable.weighted ((h.tilted a).integrable μ)).const_mul _), integral_const_mul,
    h.tilt_mass, h.tilt_test]
  ring

theorem tilt_entropy (h : CenteredMode μ φ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : 0 < k) :
    particleKL μ (productDensity k (tilt φ a)) (fun _ => 1) ≤ ENNReal.ofReal (a ^ 2 / 2) := by
  have he (x) : (tilt φ a x - 1) ^ 2 / 1 = a ^ 2 * φ x ^ 2 := by simp [tilt, mul_pow]
  have hi : Integrable (fun x => (tilt φ a x - 1) ^ 2 / 1) μ := by
    simp_rw [he]
    exact ((h.observable.pow 2).integrable μ).const_mul _
  apply le_trans (particleKL_tensor_le_pearson hk (ae_of_all _ (h.tilt_nonneg ha ha'))
    (ae_of_all _ fun _ => zero_lt_one) (h.tilt_mass a) (by simp) hi)
  simp_rw [he, integral_const_mul, h.second]
  exact le_of_eq (by congr 1; ring)

theorem tensor_test (h : CenteredMode μ φ) (ha : 0 ≤ a) (ha' : a ≤ 1) (k : ℕ) :
    (∫ x, (productDensity k (tilt φ a) x - 1) * tensorSum k φ x
      ∂Measure.pi fun _ => μ) = k * (a / 2) := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (tilt φ a x)
  have hp := h.tilt_nonneg ha ha'
  have hm := h.tilt_mass a
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_of_mass hp hm
  have hw : ∫ x, φ x ∂ν = a / 2 := by
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul (h.tilted a).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
    exact h.tilt_test a
  have hi := integrable_of_integral_eq_one (integral_productDensity k hm)
  have hb := h.observable.tensorSum k
  simp only [sub_mul, one_mul]
  rw [integral_sub (hb.weighted hi) (hb.integrable _), ← integral_product_test hp
    (h.tilted a).measurable hm, ← hw]
  exact (congrArg₂ HSub.hSub (integral_tensor_sum (h.observable.integrable ν) k)
    (integral_tensor_sum (h.observable.integrable μ) k)).trans (by rw [h.mean, mul_zero, sub_zero])

end CenteredMode
end JabinWang
