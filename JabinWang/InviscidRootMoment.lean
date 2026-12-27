import JabinWang.InviscidRoot

/-!
# Uniform bounds for the gradients of positive roots

For the n-th root of a probability density, its n-th gradient moment
is the weighted n-th score moment divided by n^n. This yields one
unweighted bound for every lower moment, independently of n and of
the minimum of the density.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real FirstOrder Finset
open scoped ENNReal NNReal

variable {d n m : ℕ} {p : Cell d → ℝ} {c M : ℝ}

noncomputable def gradientSize (p : Cell d → ℝ) (x : Cell d) :=
  ∑ j, |cellPartial j p x|

noncomputable def spatialScore (p : Cell d → ℝ) (j : Fin d) (x : Cell d) :=
  cellPartial j p x / p x

theorem gradientSize_nonneg (p : Cell d → ℝ) (x : Cell d) : 0 ≤ gradientSize p x :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem CellLipschitz.size_mem (h : CellLipschitz p) (m : ℝ≥0∞) :
    MemLp (gradientSize p) m (torusVolume d) := by
  obtain ⟨C,hC⟩ := h.2
  have hm : Measurable (gradientSize p) :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_fderiv_apply_const ℝ p (Pi.single j 1)).abs
  refine (memLp_top_of_bound (μ := torusVolume d) hm.aestronglyMeasurable (d * (C : ℝ))
    (ae_of_all _ fun x => ?_)).mono_exponent le_top
  rw [Real.norm_eq_abs, abs_of_nonneg (gradientSize_nonneg _ _)]
  simpa using sum_le_sum (s := univ) fun j _ => lipschitz_partial_bound hC j x

theorem moment_eq_power {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hi : MemLp f n μ) (hf : ∀ x, 0 ≤ f x) (hn : 0 < n) :
    (∫ x, f x ^ n ∂μ) = (eLpNorm f n μ).toReal ^ n := by
  have hx : 0 ≤ ∫ x, f x ^ n ∂μ := integral_nonneg fun x => pow_nonneg (hf x) _
  rw [hi.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hn.ne') (by simp),
    ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast, Real.norm_eq_abs, fun x => abs_of_nonneg (hf x)]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hx _), Real.rpow_inv_natCast_pow hx hn.ne']

theorem root_size_eq (h : CellLipschitz p) (hc : 0 < c) (hl : ∀ x, c ≤ p x)
    (hn : 0 < n) :
    (∫ x, gradientSize (fun y => orderRoot n (p y)) x ^ n ∂torusVolume d) =
    (1 / (n : ℝ))^n * ∫ x, (∑ j, |spatialScore p j x|)^n ∂law p := by
  have hv := (Classical.choose_spec h.2)
  have hp (x) := hc.trans_le (hl x)
  rw [law, integral_withDensity_eq_integral_toReal_smul hv.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  have hd : ∀ᵐ x ∂volume, DifferentiableAt ℝ p x := hv.ae_differentiableAt
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hd] with x hx
  have hpos : 0 ≤ orderRoot n (p x) / n := div_nonneg (orderRoot_pos _ _).le (by positivity)
  simp only [gradientSize, orderRoot_partial (hp x) hx, abs_mul, abs_of_nonneg hpos,
    ← Finset.mul_sum, ENNReal.toReal_ofReal (hp x).le, smul_eq_mul, spatialScore]
  rw [mul_pow, div_pow, orderRoot_pow hn (hp x), div_pow, one_pow]
  ring

theorem root_size_bound (h : CellLipschitz p) (hc : 0 < c) (hl : ∀ x, c ≤ p x)
    (hM : 0 ≤ M) (hs : ScoreGrowth (law p) (spatialScore p) M)
    (hm : 0 < m) (hn : m ≤ n) :
    (∫ x, gradientSize (fun y => orderRoot n (p y)) x ^ m ∂torusVolume d) ≤ M ^ m := by
  have hn' := hm.trans_le hn
  obtain ⟨hi,hb⟩ := hs n hn'
  have hr := h.root hc hl n
  rw [moment_eq_power (hr.size_mem _) (gradientSize_nonneg _) hm]
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg _ m
  refine (ENNReal.toReal_mono (hr.size_mem n).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hn)
      (hr.size_mem n).aestronglyMeasurable)).trans ?_
  apply le_of_pow_le_pow_left₀ hn'.ne' hM
  rw [← moment_eq_power (hr.size_mem _) (gradientSize_nonneg _) hn', root_size_eq h hc hl hn',
    moment_eq_power hi (fun _ => sum_nonneg fun _ _ => abs_nonneg _) hn', ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ 1 / (n : ℝ))).trans_eq (by rw [one_div, inv_mul_cancel_left₀ (by positivity : (n : ℝ) ≠ 0)])) n

end JabinWang.Inviscid
