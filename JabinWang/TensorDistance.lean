import JabinWang.TensorLower
import JabinWang.TensorMarginal

/-!
# Two-sided bounds for every choice of observed labels

When k a² ≤ 1, the L¹ distance of a k-particle marginal of the
perturbed product from the unperturbed product lies between
a √k / 4 and a √k. The lower estimate uses the fourth moment,
and the upper estimate uses normalized Pinsker.
-/

namespace JabinWang.CenteredMode
open MeasureTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a : ℝ} {k N : ℕ}

theorem tensor_distance (h : CenteredMode μ φ) (hk : 0 < k)
    (ha : 0 < a) (ha' : a ≤ 1) (hsmall : k * a ^ 2 ≤ 1) :
    let L := eLpNorm (productDensity k (tilt φ a) - productDensity k (fun _ => 1)) 1
      (Measure.pi fun _ => μ)
    ENNReal.ofReal (√k * a / 4) ≤ L ∧ L ≤ ENNReal.ofReal (√k * a) := by
  intro L
  have hm := integral_productDensity k (h.tilt_mass a)
  have hp := productDensity_nonneg k (h.tilt_nonneg ha.le ha')
  have hr : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by simp
  constructor
  · unfold L
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
      ((integrable_of_integral_eq_one hm).sub
        (integrable_of_integral_eq_one (integral_productDensity k hr)))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Pi.sub_apply, productDensity, Finset.prod_const_one, Real.norm_eq_abs]
      using h.tensor_lower hk ha ha' hsmall
  · have hb := particleKL_pinsker hk (ae_of_all _ hp) hm
      (measurable_productDensity k (h.tilted a).measurable) (fun _ => zero_lt_one) measurable_const hr
    have hi := le_sqrt_of_sq_le (hb.trans (mul_le_mul_of_nonneg_left
      (h.tilt_entropy ha.le ha' hk) (by positivity)))
    have he : (2 : ℝ≥0∞) * k * ENNReal.ofReal (a ^ 2 / 2) = ENNReal.ofReal (k * a ^ 2) := by
      rw [show (k : ℝ) * a ^ 2 = 2 * k * (a ^ 2 / 2) by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
      simp
    rw [he, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq ha.le] at hi
    exact hi

theorem marginal_distance (h : CenteredMode μ φ) (hk : 0 < k)
    (ha : 0 < a) (ha' : a ≤ 1) (hsmall : k * a ^ 2 ≤ 1) (b : Fin k ↪ Fin N) :
    let L := eLpNorm (marginalDensity μ b (productDensity N (tilt φ a)) -
      productDensity k (fun _ => 1)) 1 (Measure.pi fun _ => μ)
    ENNReal.ofReal (√k * a / 4) ≤ L ∧ L ≤ ENNReal.ofReal (√k * a) := by
  rw [marginalDensity_product b (h.tilt_mass a)]
  exact h.tensor_distance hk ha ha' hsmall

theorem marginal_error (h : CenteredMode μ φ) (hk : 0 < k) (hkN : k ≤ N)
    (ha : 0 < a) (ha' : a ≤ 1) (hsmall : k * a ^ 2 ≤ 1) :
    let L := marginalError μ k (productDensity N (tilt φ a)) (fun _ => 1)
    ENNReal.ofReal (√k * a / 4) ≤ L ∧ L ≤ ENNReal.ofReal (√k * a) :=
  ⟨(h.marginal_distance hk ha ha' hsmall (Fin.castLEEmb hkN)).1.trans (marginal_le_error _),
    iSup_le fun b => (h.marginal_distance hk ha ha' hsmall b).2⟩

end JabinWang.CenteredMode
