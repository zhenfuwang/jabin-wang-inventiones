import JabinWang.EntropyDensities
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Bounded tests for relative entropy

The exponential tangent inequality gives a lower bound for entropy that
is linear in the two densities up to an additive constant. Bounded
measurable tests approximate the entropy from below, even when the
particle density vanishes on a set of positive reference measure.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {p q φ : Ω → ℝ}

/-- The dual functional for relative entropy before division by the number of particles. -/
noncomputable def entropyTest (ν : Measure Ω) (p q φ : Ω → ℝ) : ℝ :=
  (∫ x, p x * φ x ∂ν) + 1 - (∫ x, q x * Real.exp (φ x) ∂ν)

private theorem integrable_test (hmp : ∫ x, p x ∂ν = 1) (hmq : ∫ x, q x ∂ν = 1)
    (hφ : Measurable φ) (hB : ∃ C, ∀ x, |φ x| ≤ C) :
    Integrable (fun x => p x * φ x) ν ∧ Integrable (fun x => q x * Real.exp (φ x)) ν := by
  obtain ⟨C, hC⟩ := hB
  have h₁ : MemLp φ ∞ ν := memLp_top_of_bound hφ.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa using hC x)
  have h₂ : MemLp (fun x => Real.exp (φ x)) ∞ ν := by
    refine memLp_top_of_bound hφ.exp.aestronglyMeasurable (Real.exp C) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact (le_abs_self _).trans (hC x)
  exact ⟨(integrable_of_integral_eq_one hmp).mul_of_top_left h₁,
    (integrable_of_integral_eq_one hmq).mul_of_top_left h₂⟩

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (z : ℝ) :
    x * z + x ≤ x * Real.log (x / y) + y * Real.exp z := by
  have h := mul_le_mul_of_nonneg_left
    (mul_le_entropy_exp (div_nonneg hx hy.le) z zero_lt_one) hy.le
  simp only [Real.log_one, zero_sub, div_one, mul_add, ← mul_assoc, mul_div_cancel₀ _ hy.ne'] at h
  linarith only [h]

/-- Every bounded test gives a lower bound by the exponential tangent inequality. -/
theorem entropyTest_le (hp : ∀ᵐ x ∂ν, 0 ≤ p x) (hq : ∀ᵐ x ∂ν, 0 < q x)
    (hmp : ∫ x, p x ∂ν = 1) (hmq : ∫ x, q x ∂ν = 1)
    (hi : Integrable (fun x => p x * Real.log (p x / q x)) ν)
    (hφ : Measurable φ) (hB : ∃ C, ∀ x, |φ x| ≤ C) :
    entropyTest ν p q φ ≤ ∫ x, p x * Real.log (p x / q x) ∂ν := by
  obtain ⟨hpφ, hqφ⟩ := integrable_test hmp hmq hφ hB
  have hp' := integrable_of_integral_eq_one hmp
  rw [entropyTest, sub_le_iff_le_add, ← hmp, ← integral_add hpφ hp', ← integral_add hi hqφ]
  refine integral_mono_ae (hpφ.add hp') (hi.add hqφ) ?_
  filter_upwards [hp, hq] with x hx hy
  exact tangent hx hy _

private noncomputable def cutoff (p q : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  if p x = 0 then -(n : ℝ)
  else if |Real.log (p x / q x)| ≤ n then Real.log (p x / q x) else 0

private theorem measurable_cutoff (hpm : Measurable p) (hqm : Measurable q) (n : ℕ) :
    Measurable (cutoff p q n) :=
  Measurable.ite (measurableSet_eq_fun hpm measurable_const) measurable_const
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (hpm.div hqm).log) measurable_const)
      (hpm.div hqm).log measurable_const)

omit [MeasurableSpace Ω] in
private theorem bounded_cutoff (p q : Ω → ℝ) (n : ℕ) :
    ∃ C, ∀ x, |cutoff p q n x| ≤ C := by
  refine ⟨n, fun x => ?_⟩
  unfold cutoff
  split_ifs with hz hl
  · simp
  · exact hl
  · simp

omit [MeasurableSpace Ω] in
private theorem eventually_cutoff {x : Ω} (hx : p x ≠ 0) :
    ∀ᶠ n in atTop, cutoff p q n x = Real.log (p x / q x) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop |Real.log (p x / q x)|)] with n hn
  simp [cutoff, hx, hn]

/-- Fatou's lemma recovers both finiteness and a real upper bound. -/
private theorem fatou_bound {F : ℕ → Ω → ℝ} {g : Ω → ℝ} {B : ℝ}
    (hf : ∀ n, Integrable (F n) ν) (hn : ∀ n, 0 ≤ᵐ[ν] F n)
    (hm : Measurable g) (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    (hb : ∀ n, (∫ x, F n x ∂ν) ≤ B) :
    Integrable g ν ∧ (∫ x, g x ∂ν) ≤ B := by
  have hB := (integral_nonneg_of_ae (hn 0)).trans (hb 0)
  have hg : 0 ≤ᵐ[ν] g := by
    filter_upwards [hlim, ae_all_iff.mpr hn] with x hx hx'
    exact ge_of_tendsto' hx hx'
  have h : (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≤ ENNReal.ofReal B := by
    refine le_trans (le_of_eq ?_) ((lintegral_liminf_le'
      (fun n => (hf n).aemeasurable.ennreal_ofReal)).trans ?_)
    · apply lintegral_congr_ae
      filter_upwards [hlim] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
    · apply liminf_le_of_frequently_le'
      refine (Eventually.of_forall fun n => ?_).frequently
      rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hn n)]
      exact ENNReal.ofReal_le_ofReal (hb n)
  have hi : Integrable g ν := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hg).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hg, ENNReal.ofReal_le_ofReal_iff hB] at h
  exact ⟨hi, h⟩

/-- A uniform bound on the dual tests implies finite relative entropy
with the same upper bound. The nonnegative integrands used in Fatou's
lemma include the two mass corrections. -/
theorem entropy_of_test_bound {B : ℝ} (hp : ∀ᵐ x ∂ν, 0 ≤ p x) (hq : ∀ᵐ x ∂ν, 0 < q x)
    (hmp : ∫ x, p x ∂ν = 1) (hmq : ∫ x, q x ∂ν = 1)
    (hpm : Measurable p) (hqm : Measurable q)
    (hbound : ∀ φ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) → entropyTest ν p q φ ≤ B) :
    Integrable (fun x => p x * Real.log (p x / q x)) ν ∧
      (∫ x, p x * Real.log (p x / q x) ∂ν) ≤ B := by
  let f := cutoff p q
  let F (n : ℕ) (x : Ω) := p x * f n x + q x - q x * Real.exp (f n x)
  let g (x : Ω) := p x * Real.log (p x / q x) + q x - p x
  have hpi := integrable_of_integral_eq_one hmp
  have hqi := integrable_of_integral_eq_one hmq
  have hF (n : ℕ) : Integrable (F n) ν ∧ (∫ x, F n x ∂ν) ≤ B := by
    have hm := measurable_cutoff hpm hqm n
    have hb := bounded_cutoff p q n
    obtain ⟨h₁, h₂⟩ := integrable_test hmp hmq hm hb
    refine ⟨(h₁.add hqi).sub h₂, ?_⟩
    unfold F f
    rw [integral_sub (h₁.add'' hqi) h₂, integral_add h₁ hqi, hmq]
    exact hbound _ hm hb
  have hn (n : ℕ) : 0 ≤ᵐ[ν] F n := by
    filter_upwards [hp, hq] with x hx hy
    change 0 ≤ p x * f n x + q x - q x * Real.exp (f n x)
    unfold f cutoff
    split_ifs with hz hl
    · rw [hz, zero_mul, zero_add, sub_nonneg]
      exact mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by simp))
    · rw [Real.exp_log (div_pos (hx.lt_of_ne (Ne.symm hz)) hy), mul_div_cancel₀ _ hy.ne']
      simpa [sub_nonneg] using tangent hx hy 0
    · simp
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (g x)) := by
    filter_upwards [hp, hq] with x hx hy
    by_cases hz : p x = 0
    · have h : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa [F, g, f, cutoff, hz] using (h.const_mul (q x)).const_sub (q x)
    refine tendsto_const_nhds.congr' ((eventually_cutoff (q := q) hz).mono fun n hn => ?_)
    dsimp only [F, g, f]
    rw [hn, Real.exp_log (div_pos (hx.lt_of_ne (Ne.symm hz)) hy), mul_div_cancel₀ _ hy.ne']
  have hm : Measurable g := ((hpm.mul (hpm.div hqm).log).add hqm).sub hpm
  obtain ⟨hgi, hgb⟩ := fatou_bound (fun n => (hF n).1) hn hm hlim (fun n => (hF n).2)
  have hi : Integrable (fun x => p x * Real.log (p x / q x)) ν := by
    simpa [g] using (hgi.add'' hpi).sub' hqi
  unfold g at hgb
  rw [integral_sub (hi.add'' hqi) hpi, integral_add hi hqi, hmq, hmp, add_sub_cancel_right] at hgb
  exact ⟨hi, hgb⟩

theorem integrable_entropy_of_test_bound {B : ℝ}
    (hp : ∀ᵐ x ∂ν, 0 ≤ p x) (hq : ∀ᵐ x ∂ν, 0 < q x)
    (hmp : ∫ x, p x ∂ν = 1) (hmq : ∫ x, q x ∂ν = 1)
    (hpm : Measurable p) (hqm : Measurable q)
    (hbound : ∀ φ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) → entropyTest ν p q φ ≤ B) :
    Integrable (fun x => p x * Real.log (p x / q x)) ν :=
  (entropy_of_test_bound hp hq hmp hmq hpm hqm hbound).1

/-- Every strict lower estimate of finite relative entropy is exceeded
by the dual functional of a bounded measurable test. -/
theorem exists_entropyTest_gt (hp : ∀ᵐ x ∂ν, 0 ≤ p x) (hq : ∀ᵐ x ∂ν, 0 < q x)
    (hmp : ∫ x, p x ∂ν = 1) (hmq : ∫ x, q x ∂ν = 1)
    (_hi : Integrable (fun x => p x * Real.log (p x / q x)) ν)
    (hpm : Measurable p) (hqm : Measurable q) {a : ℝ}
    (ha : a < ∫ x, p x * Real.log (p x / q x) ∂ν) :
    ∃ φ : Ω → ℝ, Measurable φ ∧ (∃ C, ∀ x, |φ x| ≤ C) ∧ a < entropyTest ν p q φ := by
  by_contra! h
  exact ha.not_ge (entropy_of_test_bound hp hq hmp hmq hpm hqm h).2

end JabinWang
