import JabinWang.RootFloor

/-!
# Removing the qualitative positivity assumption

Replacing a nonnegative density p by p + ε contracts every weighted
score moment of order at least one. This estimate also holds at
zeros because the weak gradient is given by the density times its
score. The shifted density need not have mass one.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real FirstOrder Finset
open scoped ENNReal

variable {d n : ℕ} {p : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M c ε : ℝ}

noncomputable def scoreSum (s : Fin d → Cell d → ℝ) (x : Cell d) := ∑ j, |s j x|

theorem scoreSum_nonneg (s : Fin d → Cell d → ℝ) (x : Cell d) : 0 ≤ scoreSum s x :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem CellLipschitz.add_const (h : CellLipschitz p) (ε : ℝ) :
    CellLipschitz (fun x => p x + ε) := by
  obtain ⟨hp,C,hC⟩ := h
  refine ⟨fun b x => congrArg (· + ε) (hp b x), C, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  simpa only [dist_add_right] using hC.dist_le_mul x y

theorem CellLipschitz.score_mem (h : CellLipschitz p) (hc : 0 < c) (hl : ∀ x, c ≤ p x)
    (n : ℕ) : MemLp (scoreSum (spatialScore p)) n (law p) := by
  obtain ⟨B,hb⟩ := h.bounded
  obtain ⟨K,hK⟩ := h.2
  have hm : Measurable (scoreSum (spatialScore p)) := Finset.measurable_fun_sum _ fun j _ =>
    ((measurable_fderiv_apply_const ℝ p (Pi.single j 1)).div hK.continuous.measurable).abs
  have hi : MemLp (scoreSum (spatialScore p)) n (torusVolume d) := by
    refine (memLp_top_of_bound (μ := torusVolume d) hm.aestronglyMeasurable
      (d * (K / c : ℝ)) (ae_of_all _ fun x => ?_)).mono_exponent le_top
    rw [Real.norm_eq_abs, abs_of_nonneg (scoreSum_nonneg _ _)]
    simpa [scoreSum, spatialScore] using sum_le_sum (s := univ) fun j _ =>
      quotient_bound hc (hl x) (lipschitz_partial_bound hK j x)
  exact (hi.smul_measure ENNReal.ofReal_ne_top).mono_measure
    (law_le_volume (fun x => (Real.le_norm_self _).trans (hb x)))

theorem score_shift_pointwise (hn : 1 ≤ n) (he : 0 < ε) {x : Cell d} (hx : 0 ≤ p x)
    (hg : ∀ j, cellPartial j p x = p x * s j x) :
    (p x + ε) * scoreSum (spatialScore (fun y => p y + ε)) x ^ n ≤ p x * scoreSum s x ^ n := by
  have hp := add_pos_of_nonneg_of_pos hx he
  have hr : 0 ≤ p x / (p x + ε) := by positivity
  have hu : p x / (p x + ε) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have ha : scoreSum (spatialScore (fun y => p y + ε)) x =
      p x / (p x + ε) * scoreSum s x := by
    rw [scoreSum, scoreSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hd : cellPartial j (fun y => p y + ε) x = cellPartial j p x := by
      rw [cellPartial, fderiv_add_const, cellPartial]
    rw [spatialScore, hd, hg j, mul_div_right_comm, abs_mul, abs_of_nonneg hr]
  rw [ha, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (scoreSum_nonneg _ _) _)
  exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one hr hu (show 0 < n from hn).ne') hp.le).trans_eq
    (mul_div_cancel₀ _ hp.ne')

theorem score_shift (h : CellLipschitz p) (h0 : ∀ x, 0 ≤ p x) (he : 0 < ε)
    (hg : ∀ j, ∀ᵐ x ∂torusVolume d, cellPartial j p x = p x * s j x)
    (hM : 0 ≤ M) (hs : ScoreGrowth (law p) s M) :
    ScoreGrowth (law (fun x => p x + ε)) (spatialScore (fun x => p x + ε)) M := by
  let q := fun x => p x + ε
  have hq := h.add_const ε
  have hl (x) : ε ≤ q x := le_add_of_nonneg_left (h0 x)
  have hp := (Classical.choose_spec h.2).continuous
  have hq' : Continuous q := hp.add continuous_const
  intro n hn
  have hi := hq.score_mem he hl n
  obtain ⟨ht,hb⟩ := hs n hn
  refine ⟨hi, le_of_pow_le_pow_left₀ (show 0 < n from hn).ne' (by positivity) ?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ ENNReal.toReal_nonneg hb n)
  change (eLpNorm (scoreSum (spatialScore q)) n (law q)).toReal ^ n ≤
    (eLpNorm (scoreSum s) n (law p)).toReal ^ n
  rw [← moment_eq_power hi (scoreSum_nonneg _) hn, ← moment_eq_power
    (show MemLp (scoreSum s) n (law p) from ht) (scoreSum_nonneg _) hn]
  have hu : Integrable (fun x => scoreSum s x ^ n) (law p) := by
    simpa only [Real.norm_eq_abs, fun x => abs_of_nonneg (scoreSum_nonneg s x)] using
      (show MemLp (scoreSum s) n (law p) from ht).integrable_norm_pow (show 0 < n from hn).ne'
  rw [law, integral_withDensity_eq_integral_toReal_smul hq'.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), law,
    integral_withDensity_eq_integral_toReal_smul hp.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [law, integrable_withDensity_iff_integrable_smul' hp.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hu
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hu ?_
  · exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (scoreSum_nonneg _ _) _)
  filter_upwards [ae_all_iff.mpr hg] with x hx
  rw [ENNReal.toReal_ofReal (he.le.trans (hl x)), ENNReal.toReal_ofReal (h0 x)]
  exact score_shift_pointwise hn he (h0 x) hx

end JabinWang.Inviscid
