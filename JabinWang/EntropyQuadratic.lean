import JabinWang.ChaoticReference

/-!
# Two-sided bounds for relative entropy between bounded positive densities
-/

namespace JabinWang

open MeasureTheory Set Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {p q : X → ℝ} {x y c B : ℝ}

private theorem entropy_remainder (hc : 0 < c) (hx : x ∈ Icc c B) (hy : y ∈ Icc c B)
    {b : ℝ} (hb : 0 < b) :
    ∃ z ∈ Icc c B, ∃ a : ℝ, 0 ≤ a ∧
      x * log (x / y) + y - x - (x - y) ^ 2 / (2 * b) = a / z - a / b := by
  let z := fun t : ℝ => x + t * (y - x)
  let F := fun t : ℝ => x * (log x - log (z t)) + t * (y - x) - t ^ 2 * (x - y) ^ 2 / (2 * b)
  let A := fun t : ℝ => t * (x - y) ^ 2
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ Icc c B := by
    unfold z
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.1),
        mul_nonneg ht.1 (sub_nonneg.mpr hy.1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hy.2)]
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (A t / z t - A t / b) t := by
    have hpos := hc.trans_le (hz t ht).1
    have hg := (hasDerivAt_id' t).mul_const (y - x)
    have he : HasDerivAt z (1 * (y - x)) t := hg.const_add _
    have h := ((((he.log hpos.ne').const_sub (log x)).const_mul x).add hg).sub
      ((((hasDerivAt_id' t).pow 2).mul_const ((x-y)^2)).div_const (2 * b))
    convert h using 1
    unfold A
    field_simp
    unfold z
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F (fun t => A t / z t - A t / b)
    zero_lt_one (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => hd t (Ioo_subset_Icc_self h))
  refine ⟨z t,hz t (Ioo_subset_Icc_self ht),A t,mul_nonneg ht.1.le (sq_nonneg _),?_⟩
  rw [he,log_div (hc.trans_le hx.1).ne' (hc.trans_le hy.1).ne']
  simp [F,z]
  ring

/-- A uniform scalar comparison on [c,B]. The factors 1/(2B) and
1/(2c) are the endpoint values of half the entropy curvature. -/
theorem entropy_quadratic (hc : 0 < c) (hx : x ∈ Icc c B) (hy : y ∈ Icc c B) :
    (x - y) ^ 2 / (2 * B) ≤ x * log (x / y) + y - x ∧
      x * log (x / y) + y - x ≤ (x - y) ^ 2 / (2 * c) := by
  constructor
  · obtain ⟨z,hz,a,ha,he⟩ := entropy_remainder hc hx hy (hc.trans_le (hx.1.trans hx.2))
    exact sub_nonneg.mp (he.symm ▸ sub_nonneg.mpr
      (div_le_div_of_nonneg_left ha (hc.trans_le hz.1) hz.2))
  obtain ⟨z,hz,a,ha,he⟩ := entropy_remainder hc hx hy hc
  exact sub_nonpos.mp (he.symm ▸ sub_nonpos.mpr (div_le_div_of_nonneg_left ha hc hz.1))

/-- Squared L² distance, used for bounded densities and signed vorticities. -/
noncomputable def squareGap (μ : Measure X) (p q : X → ℝ) : ℝ :=
  ∫ x, (p x - q x) ^ 2 ∂μ

theorem squareGap_nonneg (μ : Measure X) (p q : X → ℝ) :
    0 ≤ squareGap μ p q := integral_nonneg fun _ => sq_nonneg _

omit [IsProbabilityMeasure μ] in
theorem LogDensity.of_bounds (hc : 0 < c) (hp : Measurable p)
    (hm : (∫ x, p x ∂μ) = 1) (hb : ∀ x, p x ∈ Icc c B) : LogDensity μ p := by
  refine ⟨fun x => hc.trans_le (hb x).1,hp,hm,max (-log c) (log B),fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_le]
  have hl := log_le_log hc (hb x).1
  exact ⟨by linarith [le_max_left (-log c) (log B)],
    (log_le_log (hc.trans_le (hb x).1) (hb x).2).trans (le_max_right _ _)⟩

theorem squareGap_integrable (μ : Measure X) [IsFiniteMeasure μ] (hc : 0 ≤ c)
    (hp : Measurable p) (hq : Measurable q) (hp' : ∀ x, p x ∈ Icc c B)
    (hq' : ∀ x, q x ∈ Icc c B) :
    Integrable (fun x => (p x - q x) ^ 2) μ := by
  refine Integrable.of_bound (by fun_prop) (B ^ 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (by linarith [(hp' x).1,(hq' x).2]) (by linarith [(hp' x).2,(hq' x).1])

theorem LogDensity.square_bounds (hp : LogDensity μ p) (hq : LogDensity μ q) (hc : 0 < c)
    (hp' : ∀ x, p x ∈ Icc c B) (hq' : ∀ x, q x ∈ Icc c B) :
    squareGap μ p q / (2 * B) ≤ (densityKL μ p q).toReal ∧
      (densityKL μ p q).toReal ≤ squareGap μ p q / (2 * c) := by
  have hpi := integrable_of_integral_eq_one hp.mass
  have hqi := integrable_of_integral_eq_one hq.mass
  have hs := squareGap_integrable μ hc.le hp.measurable hq.measurable hp' hq'
  obtain ⟨hf,he⟩ := densityKL_formula (ae_of_all _ fun x => (hp.pos x).le)
    (ae_of_all _ hq.pos) hp.mass hq.mass
  have hi := hf.mp (hp.finite hq)
  let g := fun x => p x * log (p x / q x) + q x - p x
  have hg : Integrable g μ := (hi.add hqi).sub hpi
  have he' : (densityKL μ p q).toReal = ∫ x, g x ∂μ := by
    unfold g
    rw [integral_sub (hi.add'' hqi) hpi,integral_add hi hqi,hp.mass,hq.mass,
      add_sub_cancel_right,he]
  unfold squareGap
  rw [he', ← integral_div, ← integral_div]
  exact ⟨integral_mono (hs.div_const _) hg (fun x => (entropy_quadratic hc (hp' x) (hq' x)).1),
    integral_mono hg (hs.div_const _) (fun x => (entropy_quadratic hc (hp' x) (hq' x)).2)⟩

/-- Convert an entropy comparison into a comparison of squared distances.
The densities need no common differentiability or periodicity. -/
theorem squareGap_transfer {p₀ q₀ : X → ℝ}
    (hp : LogDensity μ p) (hq : LogDensity μ q) (hp₀ : LogDensity μ p₀)
    (hq₀ : LogDensity μ q₀) (hc : 0 < c)
    (hp' : ∀ x, p x ∈ Icc c B) (hq' : ∀ x, q x ∈ Icc c B)
    (hi : ∀ x, p₀ x ∈ Icc c B) (hj : ∀ x, q₀ x ∈ Icc c B)
    {R b : ℝ} (hb : 0 ≤ b)
    (he : densityKL μ p q ≤ ENNReal.ofReal (Real.exp R) *
      (densityKL μ p₀ q₀ + ENNReal.ofReal b)) :
    squareGap μ p q / (2 * B) ≤ Real.exp R * (squareGap μ p₀ q₀ / (2 * c) + b) := by
  have ha := hp₀.finite hq₀
  have hf : ENNReal.ofReal (Real.exp R) * (densityKL μ p₀ q₀ + ENNReal.ofReal b) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.ofReal_ne_top⟩)
  have hl := ENNReal.toReal_mono hf he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_add ha ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hb] at hl
  exact (hp.square_bounds hq hc hp' hq').1.trans (hl.trans
    (mul_le_mul_of_nonneg_left (add_le_add (hp₀.square_bounds hq₀ hc hi hj).2 le_rfl)
      (Real.exp_pos _).le))

end JabinWang
