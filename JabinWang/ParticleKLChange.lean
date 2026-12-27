import JabinWang.ParticleKL

/-!
# Changing the product reference with a one-particle Rényi divergence
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} {p : (Fin N → X) → ℝ} {q r : X → ℝ} {Z c D : ℝ}

omit [MeasurableSpace X] in
/-- The tilt by the one-particle likelihood ratio has mass one for
`Z = ∫ q²/r`. Its logarithmic normalization is additive under tensorization. -/
private theorem log_tilt (hq : ∀ x, 0 < q x) (hr : ∀ x, 0 < r x)
    (hZ : 0 < Z) (x : Fin N → X) :
    Real.log (productDensity N (fun y => q y ^ 2 / r y / Z) x) =
      2 * Real.log (productDensity N q x) - Real.log (productDensity N r x) -
        N * Real.log Z := by
  have hq' : 0 < productDensity N q x := Finset.prod_pos fun i _ => hq (x i)
  have hr' : 0 < productDensity N r x := Finset.prod_pos fun i _ => hr (x i)
  have ht : productDensity N (fun y => q y ^ 2 / r y / Z) x =
      productDensity N q x ^ 2 / productDensity N r x / Z ^ N := by
    simp [productDensity, Finset.prod_div_distrib, Finset.prod_pow]
  rw [ht, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) hr'.ne', Real.log_pow, Real.log_pow, Nat.cast_ofNat]

/-- The comparison costs the order-two Rényi divergence of the
one-particle densities. There is no factor growing with the particle count. -/
theorem particleEntropy_change (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hq : ∀ x, 0 < q x) (hqm : ∫ x, q x ∂μ = 1)
    (hr : ∀ x, 0 < r x) (hrm : ∫ x, r x ∂μ = 1)
    (hqf : particleKL μ p q ≠ ∞) (hrf : particleKL μ p r ≠ ∞)
    (hZ : 0 < Z) (hz : (∫ x, q x ^ 2 / r x ∂μ) = Z) :
    particleEntropy μ p r ≤ 2 * particleEntropy μ p q + Real.log Z := by
  let s (y : X) := q y ^ 2 / r y / Z
  have hs (y : X) : 0 < s y := div_pos (div_pos (pow_pos (hq y) _) (hr y)) hZ
  have hsm : (∫ y, s y ∂μ) = 1 := by
    simp only [s, integral_div, hz, div_self hZ.ne']
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn' : 0 ≤ particleEntropy μ p s :=
    (particleKL_formula hN hp hm (ae_of_all _ hs) hsm).2 ▸ ENNReal.toReal_nonneg
  have hiq := (particleKL_formula hN hp hm (ae_of_all _ hq) hqm).1.mp hqf
  have hir := (particleKL_formula hN hp hm (ae_of_all _ hr) hrm).1.mp hrf
  have hi := integrable_of_integral_eq_one hm
  have he (x : Fin N → X) :
      p x * Real.log (p x / productDensity N s x) =
        2 * (p x * Real.log (p x / productDensity N q x)) -
          p x * Real.log (p x / productDensity N r x) + N * Real.log Z * p x := by
    by_cases hx : p x = 0
    · simp [hx]
    have hs' : 0 < productDensity N s x := Finset.prod_pos fun i _ => hs (x i)
    have hq' : 0 < productDensity N q x := Finset.prod_pos fun i _ => hq (x i)
    have hr' : 0 < productDensity N r x := Finset.prod_pos fun i _ => hr (x i)
    rw [Real.log_div hx hs'.ne', Real.log_div hx hq'.ne', Real.log_div hx hr'.ne',
      show Real.log (productDensity N s x) = _ from log_tilt hq hr hZ x]
    ring
  unfold particleEntropy normalizedRelativeEntropy at hn' ⊢
  simp_rw [he] at hn'
  rw [integral_add ((hiq.const_mul 2).sub' hir) (hi.const_mul (N * Real.log Z)),
    integral_sub (hiq.const_mul 2) hir, integral_const_mul, integral_const_mul, hm] at hn'
  field_simp at hn' ⊢
  linarith

/-- Bounding the one-particle cost quadratically uses the cancellation
of the first variation at probability densities of the same mass. -/
theorem renyi_two_bound (hqm : ∫ x, q x ∂μ = 1) (hrm : ∫ x, r x ∂μ = 1)
    (hc : 0 < c) (hr : ∀ x, c ≤ r x) (hd : ∀ x, |q x - r x| ≤ D) :
    0 < (∫ x, q x ^ 2 / r x ∂μ) ∧ Real.log (∫ x, q x ^ 2 / r x ∂μ) ≤ D ^ 2 / c := by
  have hiq := integrable_of_integral_eq_one hqm
  have hir := integrable_of_integral_eq_one hrm
  let f (x : X) := (q x - r x) ^ 2 / r x
  have hf (x : X) : 0 ≤ f x := div_nonneg (sq_nonneg _) (hc.le.trans (hr x))
  have hb (x : X) : f x ≤ D ^ 2 / c :=
    div_le_div₀ (sq_nonneg _) (sq_le_sq.mpr ((hd x).trans (le_abs_self _))) hc (hr x)
  have hi : Integrable f μ := by
    have hfm : AEStronglyMeasurable f μ := (((hiq.aemeasurable.sub hir.aemeasurable).pow_const
      (2 : ℕ)).div hir.aemeasurable).aestronglyMeasurable
    exact Integrable.of_bound hfm (D ^ 2 / c) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf x)]
      exact hb x)
  have he (x : X) : q x ^ 2 / r x = f x + (2 * q x - r x) := by
    have hx := hc.trans_le (hr x)
    unfold f
    field_simp
    ring
  simp_rw [he]
  rw [integral_add hi ((hiq.const_mul 2).sub' hir), integral_sub (hiq.const_mul 2) hir,
    integral_const_mul, hqm, hrm, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
  have hn : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf
  have hp := add_pos_of_nonneg_of_pos hn zero_lt_one
  refine ⟨hp, (Real.log_le_sub_one_of_pos hp).trans ?_⟩
  rw [add_sub_cancel_right]
  simpa using integral_mono hi (integrable_const (D ^ 2 / c)) hb

/-- A uniform perturbation of a positive bounded product reference.
The left side and the input bound both use the extended KL divergence. -/
theorem particleKL_change {B b : ℝ} (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hc : 0 < c) (hq : ∀ x, c ≤ q x ∧ q x ≤ B)
    (hqm : ∫ x, q x ∂μ = 1) (hqme : Measurable q)
    (hr : ∀ x, c ≤ r x ∧ r x ≤ B) (hrm : ∫ x, r x ∂μ = 1) (hrme : Measurable r)
    (hd : ∀ x, |q x - r x| ≤ D) (hb : 0 ≤ b)
    (hk : particleKL μ p q ≤ ENNReal.ofReal b) :
    particleKL μ p r ≤ ENNReal.ofReal (2 * b + D ^ 2 / c) := by
  have he {v : X → ℝ} (hv : ∀ x, c ≤ v x ∧ v x ≤ B) (hvm : ∫ x, v x ∂μ = 1)
      (hve : Measurable v) :
      particleKL μ p v ≠ ∞ ↔ absoluteKL (Measure.pi fun _ => μ) p ≠ ∞ := by
    apply particleKL_finite_iff (B := max (-Real.log c) (Real.log B)) hN hp hm
      (fun x => hc.trans_le (hv x).1) hvm hve
    intro x
    rw [Real.norm_eq_abs, abs_le, neg_le]
    exact ⟨(neg_le_neg (Real.log_le_log hc (hv x).1)).trans (le_max_left _ _),
      (Real.log_le_log (hc.trans_le (hv x).1) (hv x).2).trans (le_max_right _ _)⟩
  have hqf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  have hrf := (he hr hrm hrme).mpr ((he hq hqm hqme).mp hqf)
  have hqp (x) := hc.trans_le (hq x).1
  have hrp (x) := hc.trans_le (hr x).1
  obtain ⟨hZ,hcost⟩ := renyi_two_bound hqm hrm hc (fun x => (hr x).1) hd
  have hl := particleEntropy_change hN hp hm hqp hqm hrp hrm hqf hrf hZ rfl
  rw [← (particleKL_formula hN hp hm (ae_of_all _ hrp) hrm).2,
    ← (particleKL_formula hN hp hm (ae_of_all _ hqp) hqm).2] at hl
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
  rw [ENNReal.toReal_ofReal hb] at ht
  rw [← ENNReal.ofReal_toReal hrf]
  exact ENNReal.ofReal_le_ofReal (hl.trans (add_le_add
    (mul_le_mul_of_nonneg_left ht (by norm_num)) hcost))

end JabinWang
