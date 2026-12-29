import JabinWang.JFA.Theorem3
import JabinWang.TiltedEnvelope

/-!
# The exponential hypothesis (1.8) and linear growth of moments

We retain the logarithmic dependence on the integral in (1.8). The
constant is uniform in the law and hence in time. The reverse implication
uses the Taylor series with its full interval of admissible exponents.
-/

namespace JabinWang.JFA

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {g : Z → ℝ} {δ θ A : ℝ}

/-- A bound for the exponential integral, including its finiteness. -/
structure ExponentialBound (μ : Measure Z) (g : Z → ℝ) (δ θ : ℝ) : Prop where
  positive : 0 < δ
  measurable : Measurable g
  nonneg : ∀ z, 0 ≤ g z
  integrable : Integrable (fun z => Real.exp (δ * g z)) μ
  bound : ∫ z, Real.exp (δ * g z) ∂μ ≤ θ

theorem ExponentialBound.one_le (h : ExponentialBound μ g δ θ) : 1 ≤ θ := by
  have hi := integral_mono (integrable_const (μ := μ) (1 : ℝ)) h.integrable
    (fun z => Real.one_le_exp (mul_nonneg h.positive.le (h.nonneg z)))
  simpa using hi.trans h.bound

/-- Uniform bound for the ratios of integer moment roots to their orders. -/
def slope (δ θ : ℝ) : ℝ := 2 * ((1 + Real.log θ) / δ)

theorem slope_pos (hd : 0 < δ) (ht : 1 ≤ θ) : 0 < slope δ θ := by
  have := Real.log_nonneg ht
  unfold slope
  positivity

private theorem scaled_power {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 1 ≤ n)
    (hd : 0 < δ) (ht : 1 ≤ θ) :
    x ^ n ≤ ((n : ℝ) * ((1 + Real.log θ) / δ)) ^ n * (1 + Real.exp (δ*x) / θ) := by
  have ht' : 0 < θ := zero_lt_one.trans_le ht
  have hl := Real.log_nonneg ht
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let b := (n : ℝ) * ((1 + Real.log θ) / δ)
  have hb : 0 < b := by unfold b; positivity
  rcases le_total x b with h|h
  · exact (pow_le_pow_left₀ hx h n).trans
      (le_mul_of_one_le_right (pow_nonneg hb.le _) (by simp; positivity))
  have hu : 1 ≤ x / b := (one_le_div hb).mpr h
  have hu' : (n : ℝ) * (1 + Real.log θ) * (x / b) = δ * x := by
    dsimp [b]
    field_simp
  have ha : (n : ℝ) * (x / b - 1) ≤ δ * x - Real.log θ := by
    have hprod := mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le hn' hu) hl
    rw [← hu']
    nlinarith
  change x ^ n ≤ b ^ n * _
  rw [← div_le_iff₀' (pow_pos hb n), ← div_pow]
  calc
    _ ≤ Real.exp (x / b - 1) ^ n := pow_le_pow_left₀ (by positivity)
      (by simpa using Real.add_one_le_exp (x / b - 1)) _
    _ = Real.exp (n * (x / b - 1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (δ*x - Real.log θ) := Real.exp_le_exp.mpr ha
    _ ≤ _ := by rw [Real.exp_sub, Real.exp_log ht']; linarith

/-- From (1.8) to the moment hypothesis of Theorem 3. -/
theorem ExponentialBound.growth (h : ExponentialBound μ g δ θ) :
    LpGrowth μ g (slope δ θ) := by
  intro n hn
  have hn' : 0 < n := hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn'.ne'
  have ht := h.one_le
  have ht' : 0 < θ := zero_lt_one.trans_le ht
  have hl := Real.log_nonneg ht
  have hd := h.positive
  let b := (n : ℝ) * ((1 + Real.log θ) / δ)
  have hb : 0 ≤ b := by unfold b; positivity
  have hi : Integrable (fun z => b ^ n * (1 + Real.exp (δ * g z) / θ)) μ :=
    ((integrable_const _).add (h.integrable.div_const θ)).const_mul _
  have hle (z) := scaled_power (h.nonneg z) hn h.positive ht
  have hi' : Integrable (fun z => g z ^ n) μ := by
    refine hi.mono' (h.measurable.pow_const _).aestronglyMeasurable (ae_of_all μ fun z => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (h.nonneg _) _)]
    exact hle z
  have hv : MemLp g n μ := by
    apply (integrable_norm_rpow_iff h.measurable.aestronglyMeasurable hn0 (by simp)).mp
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_of_nonneg (h.nonneg _)]
      using hi'
  refine ⟨hv, ?_⟩
  have hnz := slope_pos hd ht
  have ha : 0 ≤ ∫ z, g z ^ n ∂μ := integral_nonneg fun z => pow_nonneg (h.nonneg _) _
  apply le_of_pow_le_pow_left₀ hn'.ne' (by positivity)
  rw [hv.eLpNorm_eq_integral_rpow_norm hn0 (by simp), ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast, Real.norm_of_nonneg (h.nonneg _)]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ha _), Real.rpow_inv_natCast_pow ha hn'.ne']
  refine (integral_mono hi' hi hle).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) (h.integrable.div_const _),
    integral_div, integral_const, measureReal_univ_eq_one, one_smul,
    show (n:ℝ) * slope δ θ = b * 2 by unfold slope b; ring, mul_pow b 2]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hn'.ne'))
    (pow_nonneg hb n)
  linarith [(div_le_one ht').mpr h.bound]

/-- The two forms of the assumption are equivalent for nonnegative observables. -/
theorem exponential_iff_growth (hm : Measurable g) (hg : ∀ z, 0 ≤ g z) :
    (∃ δ θ, ExponentialBound μ g δ θ) ↔ (∃ A, 0 ≤ A ∧ LpGrowth μ g A) := by
  constructor
  · rintro ⟨δ,θ,h⟩
    exact ⟨_, (slope_pos h.positive h.one_le).le, h.growth⟩
  · rintro ⟨A,hA,h⟩
    obtain ⟨c,hc,hi⟩ := h.small_exp hg hA
    exact ⟨c, _, hc, hm, hg, hi, le_rfl⟩

end
end JabinWang.JFA
