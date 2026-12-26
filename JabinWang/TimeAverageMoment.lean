import JabinWang.TimeAverage

/-!
# Exponential moments of forward time averages

Jensen's inequality transfers a local exponential moment to a forward
average without changing the exponential rate. On a finite time cylinder
the enlarged observation region is independent of the averaging length
up to length one. The entropy estimate then gives convergence in the
weighted time-position marginal.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology Pointwise

variable {d : ℕ} {h c t : ℝ} {f g : ℝ × Cell d → ℝ}

private theorem add_time_shift (z : ℝ × Cell d) (s : ℝ) :
    z + (s, 0) = (z.1 + s, z.2) := by
  cases z
  simp

/-- A spatial envelope is unchanged along each time segment. -/
theorem timeAverage_mono_bound {b : Cell d → ℝ}
    (hle : ∀ᵐ z ∂cellTimeVolume d, ‖f z‖ ≤ b z.2) (hh : 0 < h) :
    ∀ᵐ z ∂cellTimeVolume d, ‖timeAverage h f z‖ ≤ b z.2 := by
  have hp : Measure.QuasiMeasurePreserving
      (fun p : (ℝ × Cell d) × ℝ => (p.1.1 + p.2, p.1.2))
      ((cellTimeVolume d).prod volume) (cellTimeVolume d) := by
    refine QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun s => ?_)
    simpa only [add_time_shift] using
      (measurePreserving_add_right (cellTimeVolume d) (s, 0)).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hp.ae hle)] with z hz
  have hi : ‖∫ s in (0 : ℝ)..h, f (z.1 + s, z.2)‖ ≤ b z.2 * |h - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const_ae (hz.mono fun _ hs _ => hs)
  rw [timeAverage, norm_mul, Real.norm_of_nonneg (inv_pos.mpr hh).le, inv_mul_le_iff₀ hh]
  simpa only [sub_zero, abs_of_pos hh, mul_comm] using hi

/-- Translation invariance of space-time volume makes time averaging
mass preserving for any integrable measurable function on the cover. -/
theorem integral_timeAverage (hm : Measurable f) (hf : Integrable f (cellTimeVolume d))
    (hh : 0 < h) :
    Integrable (timeAverage h f) (cellTimeVolume d) ∧
      (∫ z, timeAverage h f z ∂cellTimeVolume d) = ∫ z, f z ∂cellTimeVolume d := by
  let ν := cellTimeVolume d
  let m := (volume : Measure ℝ).restrict (Ioc 0 h)
  let F := fun (z : ℝ × Cell d) (s : ℝ) => f (z + (s, 0))
  have hFm : Measurable (Function.uncurry F) := by
    exact hm.comp (measurable_fst.add (measurable_snd.prodMk measurable_const))
  have hFi : Integrable (Function.uncurry F) (ν.prod m) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun s => ?_, ?_⟩
    · exact (measurePreserving_add_right ν (s, 0)).integrable_comp_of_integrable hf
    · have he (s : ℝ) : (∫ z, ‖F z s‖ ∂ν) = ∫ z, ‖f z‖ ∂ν :=
        integral_add_right_eq_self (fun z => ‖f z‖) (s, 0)
      simp only [Function.uncurry_apply_pair, he]
      exact integrable_const _
  have hrepr : timeAverage h f = fun z => h⁻¹ * ∫ s, F z s ∂m := by
    funext z
    simp only [timeAverage, intervalIntegral.integral_of_le hh.le, m, F,
      add_time_shift]
  rw [hrepr]
  refine ⟨hFi.integral_prod_left.const_mul _, ?_⟩
  change (∫ z, h⁻¹ * ∫ s, F z s ∂m ∂ν) = ∫ z, f z ∂ν
  rw [integral_const_mul, integral_integral_swap hFi]
  have he (s : ℝ) : (∫ z, F z s ∂ν) = ∫ z, f z ∂ν := integral_add_right_eq_self f (s, 0)
  simp only [he, m, ← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, inv_mul_cancel_left₀ hh.ne']

/-- Local integrability suffices for linearity almost everywhere. -/
theorem timeAverage_add (hm : Measurable f) (hf : LocallyIntegrable f (cellTimeVolume d))
    (hm' : Measurable g) (hg : LocallyIntegrable g (cellTimeVolume d)) (h : ℝ) :
    timeAverage h (f + g) =ᵐ[cellTimeVolume d] timeAverage h f + timeAverage h g := by
  filter_upwards [timeAverage_intervalIntegrable hm hf, timeAverage_intervalIntegrable hm' hg]
    with z hz hz'
  simp only [timeAverage, Pi.add_apply, intervalIntegral.integral_add (hz h) (hz' h), mul_add]

/-- Jensen's inequality on almost every time segment of a fixed length. -/
theorem timeAverage_exp_le (hm : Measurable f) (hf : LocallyIntegrable f (cellTimeVolume d))
    (hc : 0 ≤ c) (hx : LocallyIntegrable (fun z => Real.exp (c * |f z|)) (cellTimeVolume d))
    (hh : 0 < h) :
    ∀ᵐ z ∂cellTimeVolume d, Real.exp (c * |timeAverage h f z|) ≤
      timeAverage h (fun w => Real.exp (c * |f w|)) z := by
  have hm' : Measurable (fun z => Real.exp (c * |f z|)) :=
    (measurable_const.mul (continuous_abs.measurable.comp hm)).exp
  have h1 : (∫ _s in Ioc (0 : ℝ) h, h⁻¹) = 1 := by
    rw [← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_inv_cancel₀ hh.ne']
  filter_upwards [timeAverage_intervalIntegrable hm hf, timeAverage_intervalIntegrable hm' hx]
    with z hz hz'
  have hfi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp (hz h)
  have hxi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp (hz' h)
  simp only [timeAverage, intervalIntegral.integral_of_le hh.le, ← integral_const_mul]
  exact exp_abs_integral_le (f := fun s => f (z.1 + s, z.2)) hc
    (fun _ => (inv_pos.mpr hh).le) (integrable_const _) h1
    (hfi.integrable.const_mul _) (hxi.integrable.const_mul _)

/-- A forward average preserves the local exponential moment at its
original positive rate. -/
theorem HasLocalExpMoment.timeAverage (hf : HasLocalExpMoment f) (hh : 0 < h) :
    HasLocalExpMoment (timeAverage h f) := by
  have hi := hf.locallyIntegrable
  obtain ⟨hm, c, hc, hx⟩ := hf
  have hg := timeAverage_measurable hm h
  have hx' : Measurable (fun z => Real.exp (c * |f z|)) :=
    (measurable_const.mul (continuous_abs.measurable.comp hm)).exp
  refine ⟨hg, c, hc, (timeAverage_locallyIntegrable hx' hx hh).mono
    (measurable_const.mul (continuous_abs.measurable.comp hg)).exp.aestronglyMeasurable ?_⟩
  filter_upwards [timeAverage_exp_le hm hi hc.le hx hh] with z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hz.trans (Real.le_norm_self _)

/-- All forward averages of length at most one sample a common compact
enlargement of the time cylinder. The bound uses the original moment on
this enlargement and is uniform in the averaging length. -/
theorem timeAverage_exp_bound (hc : 0 < c) (hm : Measurable f)
    (hf : LocallyIntegrable f (cellTimeVolume d))
    (hx : LocallyIntegrable (fun z => Real.exp (c * |f z|)) (cellTimeVolume d)) :
    let ν := (volume.restrict (Ioc 0 t)).prod (torusVolume d)
    ∃ C : ℝ, ∀ h ∈ Ioc (0 : ℝ) 1,
      Integrable (fun z => Real.exp (c * |timeAverage h f z|)) ν ∧
      (∫ z, Real.exp (c * |timeAverage h f z|) ∂ν) ≤ C := by
  intro ν
  let K := Icc 0 (t + 1) ×ˢ univ.pi (fun _ : Fin d => Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  let F := K.indicator (fun z => Real.exp (c * |f z|))
  have hFm : Measurable F :=
    (measurable_const.mul (continuous_abs.measurable.comp hm)).exp.indicator hK.measurableSet
  have hFi : Integrable F (cellTimeVolume d) :=
    (hx.integrableOn_isCompact hK).integrable_indicator hK.measurableSet
  have hν : ν ≤ cellTimeVolume d := by
    unfold ν torusVolume cellTimeVolume
    rw [Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hcell : ∀ᵐ z ∂ν, z.1 ∈ Ioc 0 t ∧ ∀ j, z.2 j ∈ Ico 0 1 := by
    unfold ν torusVolume
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico))] with z hz
    exact ⟨hz.1, fun j => hz.2 j (mem_univ _)⟩
  refine ⟨∫ z, F z ∂cellTimeVolume d, fun h hh => ?_⟩
  obtain ⟨ha, he⟩ := integral_timeAverage hFm hFi hh.1
  have hle : ∀ᵐ z ∂ν, Real.exp (c * |timeAverage h f z|) ≤ timeAverage h F z := by
    filter_upwards [ae_mono hν (timeAverage_exp_le hm hf hc.le hx hh.1), hcell] with z hz hzc
    refine hz.trans_eq ?_
    simp only [timeAverage, intervalIntegral.integral_of_le hh.1.le]
    apply congrArg (h⁻¹ * ·)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hz' : (z.1 + s, z.2) ∈ K :=
      ⟨⟨add_nonneg hzc.1.1.le hs.1.le, add_le_add hzc.1.2 (hs.2.trans hh.2)⟩,
        fun j _ => Ico_subset_Icc_self (hzc.2 j)⟩
    exact (indicator_of_mem hz' (fun w => Real.exp (c * |f w|))).symm
  have hi : Integrable (fun z => Real.exp (c * |timeAverage h f z|)) ν := by
    refine (ha.mono_measure hν).mono' ?_ ?_
    · exact (measurable_const.mul (continuous_abs.measurable.comp
        (timeAverage_measurable hm h))).exp.aestronglyMeasurable
    · simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hle
  refine ⟨hi, (integral_mono_ae hi (ha.mono_measure hν) hle).trans ?_⟩
  have hp : 0 ≤ᵐ[cellTimeVolume d] timeAverage h F := by
    refine ae_of_all _ fun z => ?_
    rw [timeAverage, intervalIntegral.integral_of_le hh.1.le]
    exact mul_nonneg (inv_pos.mpr hh.1).le (integral_nonneg fun _ =>
      indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
  exact (integral_mono_measure hν hp ha).trans_eq he

/-- Forward averaging converges in the time-position marginal of a
particle law with finite space-time entropy. -/
theorem timeAverage_weighted {N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {h : ℕ → ℝ}
    (i : Fin N) (hh : ∀ n, h n ∈ Ioc 0 1) (htend : Tendsto h atTop (𝓝 0))
    (hf : HasLocalExpMoment f) (hp : ∀ s x, 0 ≤ ρ s x)
    (hi : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (he : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi (fun _ : Fin N => torusVolume d)))) :
    LpApproximation ((particleLaw (Measure.pi fun _ : Fin N => torusVolume d) ρ t).map
      (timePosition i)) 1 (fun n => timeAverage (h n) f) f := by
  let m := (volume : Measure ℝ).restrict (Ioc 0 t)
  let μ := Measure.pi (fun _ : Fin N => torusVolume d)
  let ν := m.prod (torusVolume d)
  have hπ : MeasurePreserving (timePosition i) (m.prod μ) ν :=
    (MeasurePreserving.id m).prod (measurePreserving_eval (fun _ : Fin N => torusVolume d) i)
  have hac : ν ≪ cellTimeVolume d :=
    (show m ≪ volume from Measure.absolutelyContinuous_restrict).prod
      (show torusVolume d ≪ volume from Measure.absolutelyContinuous_restrict)
  have hi' := hf.locallyIntegrable
  obtain ⟨hm, c, hc, hx⟩ := hf
  obtain ⟨C, hC⟩ := timeAverage_exp_bound (t := t) hc hm hi' hx
  have hg (n) := timeAverage_measurable hm (h n)
  have ht : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall fun n => (hh n).1⟩
  have hl : ∀ᵐ z ∂ν, Tendsto (fun n => timeAverage (h n) f z) atTop (𝓝 (f z)) :=
    hac.ae_le ((timeAverage_ae hm hi').mono fun _ hz => hz.comp ht)
  refine LpApproximation.of_pullback hπ.measurable
    (fun n => (hg n).aestronglyMeasurable) hm.aestronglyMeasurable ?_
  refine entropy_weighted_limit (ρ := Function.uncurry ρ) (C := C)
    (ae_of_all _ fun z => hp z.1 z.2) hi he
    (fun n => ((hg n).comp hπ.measurable).aemeasurable) (hm.comp hπ.measurable).aemeasurable
    (hπ.quasiMeasurePreserving.ae hl) hc
    (fun n => hπ.integrable_comp_of_integrable (hC _ (hh n)).1)
    (hπ.integrable_comp_of_integrable (integrable_cellTime hx)) ?_
  intro n
  have hb := hC _ (hh n)
  change Integrable _ ν ∧ (∫ z, Real.exp (c * |timeAverage (h n) f z|) ∂ν) ≤ C at hb
  rw [← hπ.map_eq] at hb
  rw [integral_map hπ.aemeasurable hb.1.aestronglyMeasurable] at hb
  exact hb.2

end JabinWang
