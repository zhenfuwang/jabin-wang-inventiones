import JabinWang.MarginalError
import JabinWang.TraceEstimate

/-!
# Tests for the L¹ distance between a marginal and a reference product

The maximizing bounded test can be chosen at the target time. The
reference integral is continuous even for a merely measurable test.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {N k d : ℕ} {v : ℝ → Cell d → ℝ} {t c : ℝ}

theorem l1_test_le {p q φ : X → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal ((∫ x, p x * φ x ∂μ) - ∫ x, q x * φ x ∂μ) ≤ eLpNorm (p - q) 1 μ := by
  have hφ : BoundedObservable φ := ⟨hm, 1, hb⟩
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hp.sub hq),
    ← integral_sub (hφ.weighted hp) (hφ.weighted hq)]
  refine ENNReal.ofReal_le_ofReal
    (integral_mono ((hφ.weighted hp).sub (hφ.weighted hq)) (hp.sub hq).norm fun x => ?_)
  simp only [Pi.sub_apply, ← sub_mul, Real.norm_eq_abs]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

theorem marginal_test_le [IsProbabilityMeasure μ] {p : (Fin N → X) → ℝ} {r : X → ℝ}
    (a : Fin k ↪ Fin N) (hp : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hr : ∫ x, r x ∂μ = 1) {φ : (Fin k → X) → ℝ}
    (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal ((∫ x, p x * φ (x ∘ a) ∂Measure.pi fun _ => μ) -
      ∫ y, productDensity k r y * φ y ∂Measure.pi fun _ => μ) ≤ marginalError μ k p r := by
  rw [← marginalDensity_test a hp (show BoundedObservable φ from ⟨hm, 1, hb⟩)]
  exact (l1_test_le (integrable_of_integral_eq_one (marginalDensity_mass a hp))
    (integrable_of_integral_eq_one (integral_productDensity k hr)) hm hb).trans
    (marginal_le_error a)

theorem TraceReference.test_continuous (h : TraceReference v t c) {φ : (Fin k → Cell d) → ℝ}
    (hm : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    ContinuousOn (fun u => ∫ x, productDensity k (v u) x * φ x
      ∂Measure.pi fun _ => torusVolume d) (Icc 0 t) := by
  obtain ⟨C, hC⟩ := h.logBound
  refine continuousOn_of_dominated
    (fun u hu => ((measurable_productDensity k (h.measurable hu)).mul hm).aestronglyMeasurable)
    ?_ (integrable_const (Real.exp (k * C))) ?_
  · intro u hu
    filter_upwards with x
    have hp := h.prod_pos hu x
    rw [norm_mul, Real.norm_eq_abs (φ x), Real.norm_of_nonneg hp.le]
    refine (mul_le_of_le_one_right hp.le (hb x)).trans ?_
    rw [Real.exp_nat_mul]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod (s := Finset.univ) (f := fun i => v u (x i))
        (g := fun _ => Real.exp C) (fun i _ => (h.pos hu _).le) fun i _ => by
          change v u (x i) ≤ Real.exp C
          rw [← Real.exp_log (h.pos hu (x i)), Real.exp_le_exp]
          exact (Real.le_norm_self _).trans (hC u hu _))
  · filter_upwards with x
    refine ContinuousOn.mul ?_ continuousOn_const
    exact continuousOn_finset_prod _ fun i _ => h.continuous.comp
      (continuous_id.prodMk (continuous_const (y := x i))).continuousOn (fun u hu => ⟨hu, trivial⟩)

end JabinWang
