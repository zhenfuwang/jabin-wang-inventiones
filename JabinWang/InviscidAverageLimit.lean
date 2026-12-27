import JabinWang.InviscidHeatBalance

/-!
# Removing the averaging scale from logarithmic tests

The initial value and all endpoint observations follow by continuity.
For the gradients and the source, differentiation of time integrals
gives convergence off a single spacetime null set.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Cell d → E}
  {p b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {c B C R σ s t : ℝ}
  {h : ℕ → ℝ}

noncomputable def averageScale (s t : ℝ) (n : ℕ) :=
  min 1 (t - s) * (1 / ((n : ℝ) + 1))

theorem averageScale_spec (hs : s < t) :
    (∀ n, averageScale s t n ∈ Ioc 0 1 ∧ s + averageScale s t n ≤ t) ∧
    Tendsto (averageScale s t) atTop (𝓝[>] 0) := by
  have ha : 0 < min 1 (t - s) := lt_min one_pos (sub_pos.mpr hs)
  have hb (n) : 0 < averageScale s t n := mul_pos ha (by positivity)
  refine ⟨fun n => ?_, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hb⟩⟩
  · have hu : averageScale s t n ≤ min 1 (t - s) :=
      mul_le_of_le_one_right ha.le (div_le_self zero_le_one (by simp))
    exact ⟨⟨hb n, hu.trans (min_le_left _ _)⟩,
      by linarith only [hu.trans (min_le_right _ _)]⟩
  · simpa only [averageScale, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min 1 (t - s))

noncomputable abbrev averageScore (h : ℝ) (p : ℝ × Cell d → ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) :=
  quotientGradient (timeAverage h p) (averageGradient h g)

noncomputable def logFields [InnerProductSpace ℝ E] (e : Fin d → E) (σ : ℝ)
    (p b : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) : TestFields d :=
  ⟨fun q x => Real.log (p (q,x)), logHeat e σ p b g, quotientGradient p g⟩

noncomputable abbrev averageFields [InnerProductSpace ℝ E] (e : Fin d → E) (σ h : ℝ)
    (p b : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) :=
  logFields e σ (timeAverage h p) (timeAverage h b) (averageGradient h g)

namespace RegularDensity

theorem score (hr : RegularDensity p g c B C) (hc : 0 < c) (s : ℝ) :
    RegularGradient (quotientGradient p g) (C / c) s :=
  ⟨fun j => (hr.measurable j).div hr.continuous.measurable, fun q _ j x =>
    quotient_bound hc (hr.lower (q,x)) ((hr.slices q).bound j x)⟩

theorem value_limit (hr : RegularDensity p g c B C) (hc : 0 < c)
    (hh : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝[>] 0)) (s : ℝ) :
    ValueLimit (fun n q x => Real.log (timeAverage (h n) p (q,x)))
      (fun q x => Real.log (p (q,x))) (max (-Real.log c) (Real.log B)) s := by
  refine ⟨fun n q => ((hr.average (hh n)).slices q).continuous.measurable.log,
    fun n q _ x => log_range hc ((hr.average (hh n)).lower (q,x))
      ((le_abs_self _).trans ((hr.average (hh n)).bounded (q,x))), ?_⟩
  exact fun q _ x => ((timeAverage_tendsto hr.continuous (q,x)).comp ht).log
    (hc.trans_le (hr.lower _)).ne'

theorem score_limit (hr : RegularDensity p g c B C) (hc : 0 < c)
    (hh : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝[>] 0)) (s : ℝ) :
    GradientLimit (fun n => averageScore (h n) p g) (quotientGradient p g) (C / c) s := by
  refine ⟨fun n => (hr.average (hh n)).score hc s, hr.score hc s, ?_⟩
  apply (cellSlab_ac d s).ae_le
  apply ae_all_iff.mpr
  intro j
  filter_upwards [timeAverage_ae (hr.measurable j) (hr.local_grad j)] with z hz
  exact (hz.comp ht).div ((timeAverage_tendsto hr.continuous z).comp ht)
    (hc.trans_le (hr.lower z)).ne'

theorem heat_limit [InnerProductSpace ℝ E] (hr : RegularDensity p g c B C) (hc : 0 < c)
    (hb : SourceControl F b R) (hh : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝[>] 0))
    (e : Fin d → E) (σ s : ℝ) :
    ∀ᵐ z ∂cellSlab d s, Tendsto (fun n => (averageFields e σ (h n) p b g).heat z) atTop
      (𝓝 (logHeat e σ p b g z)) := by
  have hg := hr.score_limit hc hh ht s
  filter_upwards [hg.tendsto, (cellSlab_ac d s).ae_le
    (timeAverage_ae hb.measurable hb.locally_integrable)] with z hz hi
  have hu := gradient_tendsto (u := fun n => averageScore (h n) p g)
    (g := quotientGradient p g) (z := z) e hz
  exact ((hi.comp ht).div ((timeAverage_tendsto hr.continuous z).comp ht)
    (hc.trans_le (hr.lower z)).ne').add ((hu.norm.pow 2).const_mul σ)

end RegularDensity
end JabinWang.Inviscid
