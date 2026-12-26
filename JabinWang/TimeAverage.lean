import JabinWang.ReferenceMoments
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Forward time averages on the periodic space-time cylinder

The forward Steklov average changes only the time coordinate, preserving
the spatial structure of the reference equation.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {d : ℕ} {h C : ℝ} {f a : ℝ × Cell d → ℝ}

/-- Forward time average over an interval of length `h`. -/
noncomputable def timeAverage (h : ℝ) (f : ℝ × Cell d → ℝ) (z : ℝ × Cell d) : ℝ :=
  h⁻¹ * ∫ s in (0 : ℝ)..h, f (z.1 + s, z.2)

theorem timeAverage_periodic {v : ℝ × Cell d} (hp : Function.Periodic f v) (h : ℝ) :
    Function.Periodic (timeAverage h f) v := by
  intro z
  have he (s : ℝ) : f ((z + v).1 + s, (z + v).2) = f (z.1 + s, z.2) := by
    simpa only [Prod.fst_add, Prod.snd_add, add_right_comm z.1 v.1 s] using hp (z.1 + s, z.2)
  simp only [timeAverage, he]

theorem timeAverage_measurable (hm : Measurable f) (h : ℝ) : Measurable (timeAverage h f) := by
  have hg : Measurable (Function.uncurry (fun (z : ℝ × Cell d) (s : ℝ) =>
      f (z.1 + s, z.2))) := by unfold Function.uncurry; fun_prop
  unfold timeAverage intervalIntegral
  exact measurable_const.mul
    ((hg.stronglyMeasurable.integral_prod_right').measurable.sub
      (hg.stronglyMeasurable.integral_prod_right').measurable)

theorem timeAverage_continuous (hf : Continuous f) (h : ℝ) : Continuous (timeAverage h f) := by
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem timeAverage_bound (hb : ∀ z, ‖f z‖ ≤ C) (hh : 0 < h) (z : ℝ × Cell d) :
    ‖timeAverage h f z‖ ≤ C := by
  rw [timeAverage, norm_mul, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_le_iff₀ hh]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => hb _)).trans_eq ?_
  rw [sub_zero, abs_of_pos hh, mul_comm]

private theorem timeAverage_of_derivative (z : ℝ × Cell d)
    (hd : HasDerivAt (fun t => ∫ s in z.1..t, f (s, z.2)) (f z) z.1) :
    Tendsto (fun h => timeAverage h f z) (𝓝[>] 0) (𝓝 (f z)) := by
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsGT_le_nhdsNE _)
  simp only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] at ht
  simpa only [timeAverage, intervalIntegral.integral_comp_add_left (fun t => f (t, z.2)),
    add_zero] using ht

theorem timeAverage_tendsto (hf : Continuous f) (z : ℝ × Cell d) :
    Tendsto (fun h => timeAverage h f z) (𝓝[>] 0) (𝓝 (f z)) := by
  have hc : Continuous (fun t => f (t, z.2)) := by fun_prop
  exact timeAverage_of_derivative z
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)

/-- All shifts of a compact set through a fixed time interval stay
inside one compact set, on which the integrand can be truncated. -/
theorem timeAverage_integrableOn (hm : Measurable f) (hf : LocallyIntegrable f (cellTimeVolume d))
    (_hh : 0 < h) {K : Set (ℝ × Cell d)} (hK : IsCompact K) :
    Integrable (fun p : (ℝ × Cell d) × ℝ => f (p.1.1 + p.2, p.1.2))
      (((cellTimeVolume d).restrict K).prod (volume.restrict (Ioc 0 h))) := by
  let T := fun p : (ℝ × Cell d) × ℝ => (p.1.1 + p.2, p.1.2)
  let S := T '' (K ×ˢ Icc 0 h)
  have hT : Continuous T := by unfold T; fun_prop
  have hS : IsCompact S := (hK.prod isCompact_Icc).image hT
  let g := S.indicator f
  have hi : Integrable g (cellTimeVolume d) :=
    (hf.integrableOn_isCompact hS).integrable_indicator hS.measurableSet
  have hgm : Measurable g := hm.indicator hS.measurableSet
  have hj : Integrable (g ∘ T)
      ((cellTimeVolume d).prod (volume.restrict (Ioc 0 h))) := by
    rw [integrable_prod_iff' (hgm.comp hT.measurable).aestronglyMeasurable]
    have hshift (z : ℝ × Cell d) (s : ℝ) : (g ∘ T) (z, s) = g (z + (s, 0)) := by
      cases z
      simp [T, Prod.mk_add_mk]
    simp_rw [hshift]
    refine ⟨ae_of_all _ fun s => hi.comp_add_right _, ?_⟩
    simp_rw [integral_add_right_eq_self (fun z => ‖g z‖)]
    exact integrable_const _
  rw [Measure.prod_restrict]
  rw [← Measure.restrict_univ (μ := cellTimeVolume d), Measure.prod_restrict] at hj
  have hj' := hj.mono_measure (Measure.restrict_mono
    (prod_mono (subset_univ K) (Subset.refl _)) le_rfl :
    ((cellTimeVolume d).prod volume).restrict (K ×ˢ Ioc 0 h) ≤
      ((cellTimeVolume d).prod volume).restrict (univ ×ˢ Ioc 0 h))
  refine hj'.congr ?_
  filter_upwards [ae_restrict_mem (hK.measurableSet.prod measurableSet_Ioc)] with p hp
  exact indicator_of_mem (show T p ∈ S from ⟨p, ⟨hp.1, hp.2.1.le, hp.2.2⟩, rfl⟩) f

theorem timeAverage_locallyIntegrable (hm : Measurable f)
    (hf : LocallyIntegrable f (cellTimeVolume d)) (hh : 0 < h) :
    LocallyIntegrable (timeAverage h f) (cellTimeVolume d) := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  unfold timeAverage
  simp_rw [intervalIntegral.integral_of_le hh.le]
  exact (timeAverage_integrableOn hm hf hh hK).integral_prod_left.const_mul _

private theorem timeAverage_slices (hf : LocallyIntegrable f (cellTimeVolume d)) :
    ∀ᵐ x ∂(volume : Measure (Cell d)), LocallyIntegrable (fun t => f (t, x)) volume := by
  have hi (m n : ℕ) : ∀ᵐ x ∂(volume : Measure (Cell d)), x ∈ Metric.closedBall 0 n →
      IntegrableOn (fun t => f (t, x)) (Metric.closedBall (0 : ℝ) m) volume := by
    rw [← ae_restrict_iff' measurableSet_closedBall]
    have h := hf.integrableOn_isCompact
      ((isCompact_closedBall (0 : ℝ) m).prod (isCompact_closedBall (0 : Cell d) n))
    rw [IntegrableOn, cellTimeVolume, ← Measure.prod_restrict] at h
    exact h.prod_left_ae
  filter_upwards [ae_all_iff.mpr (fun m => ae_all_iff.mpr (hi m))] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0)
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_gt R
  exact (hx m n hn.le).mono_set (hR.trans (Metric.closedBall_subset_closedBall hm.le))

theorem timeAverage_intervalIntegrable (_hm : Measurable f)
    (hf : LocallyIntegrable f (cellTimeVolume d)) :
    ∀ᵐ z ∂cellTimeVolume d, ∀ h : ℝ, IntervalIntegrable (fun s => f (z.1 + s, z.2)) volume 0 h := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (timeAverage_slices hf)] with z hz
  intro h
  have hi : IntervalIntegrable (fun s => f (s, z.2)) volume z.1 (z.1 + h) :=
    intervalIntegrable_iff.mpr ((hz.integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc)
  simpa only [sub_self, add_sub_cancel_left] using hi.comp_add_left z.1

private theorem tendsto_from_positive_rationals {F : ℝ → ℝ} {b : ℝ}
    (hc : ∀ u, 0 < u → ContinuousAt F u)
    (ht : Tendsto (fun q : ℚ => F q) (comap (fun q : ℚ => (q : ℝ)) (𝓝[>] 0)) (𝓝 b)) :
    Tendsto F (𝓝[>] 0) (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := eventually_comap.mp (Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε))
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u, hu, fun v hv => ?_⟩
  change dist (F v) b < ε
  by_contra! hn
  have hd : ∀ᶠ t in 𝓝 v, ε / 2 < dist (F t) b :=
    ((hc v hv.1).dist continuousAt_const).eventually (lt_mem_nhds ((half_lt_self hε).trans_le hn))
  obtain ⟨w, ⟨hw, hw'⟩, q, rfl⟩ := mem_closure_iff_nhds.mp
    (Rat.denseRange_cast (𝕜 := ℝ) v) _ (inter_mem (Ioo_mem_nhds hv.1 hv.2) hd)
  exact (hs hw q rfl).not_ge hw'.le

/-- Differentiation of time sections gives a common space-time exceptional
set. Rational increments make the intermediate convergence event measurable. -/
theorem timeAverage_ae (hm : Measurable f) (hf : LocallyIntegrable f (cellTimeVolume d)) :
    ∀ᵐ z ∂cellTimeVolume d, Tendsto (fun h => timeAverage h f z) (𝓝[>] 0) (𝓝 (f z)) := by
  let L := comap (fun q : ℚ => (q : ℝ)) (𝓝[>] 0)
  have hq : ∀ᵐ z ∂cellTimeVolume d, Tendsto (fun q : ℚ => timeAverage q f z) L (𝓝 (f z)) := by
    have hmeas := measurableSet_tendsto_fun (l := L) (fun q : ℚ => timeAverage_measurable hm q) hm
    rw [cellTimeVolume, Measure.ae_prod_iff_ae_ae hmeas, Measure.ae_ae_comm hmeas]
    filter_upwards [timeAverage_slices hf] with x hx
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hx] with t ht
    exact (timeAverage_of_derivative (f := f) (t, x) (ht t)).comp tendsto_comap
  filter_upwards [hq, timeAverage_intervalIntegrable hm hf] with z hz hi
  refine tendsto_from_positive_rationals ?_ hz
  intro u hu
  exact (continuousAt_id.inv₀ hu.ne').mul
    (intervalIntegral.continuous_primitive (fun a b => (hi a).symm.trans (hi b)) 0).continuousAt

private theorem timeAverage_pairing (hm : Measurable f)
    (hf : LocallyIntegrable f (cellTimeVolume d)) (hh : 0 < h)
    {ψ : ℝ × Cell d → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    (∫ z, timeAverage h f z * ψ z ∂cellTimeVolume d) =
      h⁻¹ * ∫ s in Ioc (0 : ℝ) h, ∫ z, f z * ψ (z - (s, 0)) ∂cellTimeVolume d := by
  let μ := (cellTimeVolume d).restrict (tsupport ψ)
  let w := fun (z : ℝ × Cell d) (s : ℝ) => ψ z * f (z.1 + s, z.2)
  have hi : Integrable (Function.uncurry w) (μ.prod (volume.restrict (Ioc (0 : ℝ) h))) :=
    (timeAverage_integrableOn hm hf hh hs).bdd_mul (hc.comp continuous_fst).aestronglyMeasurable
      (by
        obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
        exact ⟨B, fun p => hB p.1⟩)
  have he (g : ℝ × Cell d → ℝ) : (∫ z, g z * ψ z ∂cellTimeVolume d) = ∫ z, ψ z * g z ∂μ := by
    trans ∫ z, g z * ψ z ∂μ
    · symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact mul_eq_zero_of_right _ (not_ne_iff.mp fun hn => hz (subset_tsupport ψ hn))
    · exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [he]
  trans h⁻¹ * ∫ z, (∫ s in Ioc (0 : ℝ) h, w z s) ∂μ
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [w, timeAverage]
    rw [intervalIntegral.integral_of_le hh.le, integral_const_mul, mul_left_comm]
  rw [integral_integral_swap hi]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [← integral_add_right_eq_self (fun z => f z * ψ (z - (s, 0))) (s, 0)]
  simp_rw [add_sub_cancel_right]
  rw [he (fun z => f (z + (s, 0)))]
  exact integral_congr_ae (ae_of_all _ fun z => by cases z; simp [w, Prod.mk_add_mk])

/-- Averaging the translated test identities commutes with every weak
directional derivative on the ambient space-time cover. -/
theorem WeakPartial.timeAverage {v : ℝ × Cell d}
    (hw : WeakPartial (cellTimeVolume d) f a v) (hm : Measurable f)
    (hf : LocallyIntegrable f (cellTimeVolume d)) (ha : Measurable a)
    (hi : LocallyIntegrable a (cellTimeVolume d)) (hh : 0 < h) :
    WeakPartial (cellTimeVolume d) (timeAverage h f) (timeAverage h a) v := by
  intro ψ hψ hs
  rw [timeAverage_pairing hm hf hh ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hs.fderiv_apply ℝ v), timeAverage_pairing ha hi hh hψ.continuous hs,
    ← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have htest := hw (fun z => ψ (z - (s, 0))) (hψ.comp (contDiff_id.sub contDiff_const))
    (hs.comp_homeomorph (Homeomorph.subRight (s, 0)))
  simp only [fderiv_comp_sub] at htest
  exact htest

private theorem timeAverage_derivative_integral (hh : 0 < h)
    {ψ : ℝ × Cell d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : ℝ × Cell d) :
    (∫ s in Ioc (0 : ℝ) h, fderiv ℝ ψ (z - (s, 0)) (1, 0)) = ψ z - ψ (z - (h, 0)) := by
  let v : ℝ × Cell d := (1, 0)
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => ψ (z - (t, 0)))
      (-fderiv ℝ ψ (z - (s, 0)) v) s := by
    have hline : HasDerivAt (fun t : ℝ => z - t • v) (-v) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_sub z
    have he := (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline
    rw [map_neg] at he
    simpa [Function.comp_def, v, Prod.smul_mk] using he
  have hc : Continuous (fun s : ℝ => -fderiv ℝ ψ (z - (s, 0)) v) :=
    (((hψ.continuous_fderiv (by simp)).comp (continuous_const.sub
      (continuous_id.prodMk continuous_const))).clm_apply continuous_const).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable (μ := volume) 0 h)
  rw [intervalIntegral.integral_of_le hh.le, integral_neg] at he
  rw [show ((0 : ℝ), (0 : Cell d)) = (0 : ℝ × Cell d) from rfl, sub_zero] at he
  simpa [v] using congrArg Neg.neg he

private theorem timeAverage_backward_integrable (hf : Continuous f) (hb : ∀ z, ‖f z‖ ≤ C)
    (h : ℝ) {ψ : ℝ × Cell d → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    Integrable (Function.uncurry (fun (s : ℝ) (z : ℝ × Cell d) => f z * ψ (z - (s, 0))))
      ((volume.restrict (Ioc 0 h)).prod (cellTimeVolume d)) := by
  have hi := hc.integrable_of_hasCompactSupport (μ := cellTimeVolume d) hs
  have hj : Integrable (fun p : ℝ × (ℝ × Cell d) => ψ (p.2 - (p.1, 0)))
      ((volume.restrict (Ioc 0 h)).prod (cellTimeVolume d)) := by
    apply (integrable_prod_iff (by fun_prop)).mpr
    simp only [sub_eq_add_neg]
    refine ⟨ae_of_all _ fun s => hi.comp_add_right _, ?_⟩
    simp_rw [integral_add_right_eq_self (fun z => ‖ψ z‖)]
    exact integrable_const _
  exact hj.bdd_mul (hf.comp continuous_snd).aestronglyMeasurable ⟨C, fun p => hb p.2⟩

/-- The averaged distributional time derivative equals the forward
difference quotient of the original continuous function almost everywhere. -/
theorem WeakPartial.timeAverage_eq (hw : WeakPartial (cellTimeVolume d) f a (1, 0))
    (hf : Continuous f) (hb : ∀ z, ‖f z‖ ≤ C) (ha : Measurable a)
    (hi : LocallyIntegrable a (cellTimeVolume d)) (hh : 0 < h) :
    ∀ᵐ z ∂cellTimeVolume d, JabinWang.timeAverage h a z = h⁻¹ * (f (z + (h, 0)) - f z) := by
  have hc : Continuous (fun z => h⁻¹ * (f (z + (h, 0)) - f z)) := by fun_prop
  apply ae_eq_of_integral_contDiff_smul_eq (timeAverage_locallyIntegrable ha hi hh)
    hc.locallyIntegrable
  intro ψ hψ hs
  have hd : Continuous (fun z => fderiv ℝ ψ z (1, (0 : Cell d))) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have he := hw.timeAverage hf.measurable hf.locallyIntegrable ha hi hh ψ hψ hs
  rw [timeAverage_pairing hf.measurable hf.locallyIntegrable hh hd
    (hs.fderiv_apply ℝ (1, 0)), integral_integral_swap
      (timeAverage_backward_integrable hf hb h hd (hs.fderiv_apply ℝ (1, 0)))] at he
  simp_rw [integral_const_mul, timeAverage_derivative_integral hh hψ] at he
  have hi₀ : Integrable (fun z => f z * ψ z) (cellTimeVolume d) :=
    (hf.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left
  have hi₁ : Integrable (fun z => f z * ψ (z - (h, 0))) (cellTimeVolume d) :=
    (hf.mul (hψ.continuous.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      (hs.comp_homeomorph (Homeomorph.subRight (h, 0))).mul_left
  simp_rw [mul_sub, integral_sub hi₀ hi₁] at he
  rw [← integral_add_right_eq_self (μ := cellTimeVolume d) (fun z => f z * ψ (z - (h, 0)))
    (h, 0)] at he
  simp only [add_sub_cancel_right] at he
  have hi₂ : Integrable (fun z => f (z + (h, 0)) * ψ z) (cellTimeVolume d) :=
    ((hf.comp (continuous_id.add continuous_const)).mul hψ.continuous).integrable_of_hasCompactSupport
      hs.mul_left
  simp only [smul_eq_mul, mul_comm (ψ _), mul_assoc, sub_mul]
  rw [integral_const_mul, integral_sub hi₂ hi₀]
  linarith only [he]

/-- A fixed positive averaging length turns the weak time derivative
of a bounded continuous function into an essentially bounded function. -/
theorem WeakPartial.timeAverage_bound (hw : WeakPartial (cellTimeVolume d) f a (1, 0))
    (hf : Continuous f) (hb : ∀ z, ‖f z‖ ≤ C) (ha : Measurable a)
    (hi : LocallyIntegrable a (cellTimeVolume d)) (hh : 0 < h) :
    ∀ᵐ z ∂cellTimeVolume d, ‖JabinWang.timeAverage h a z‖ ≤ 2 * C / h := by
  filter_upwards [hw.timeAverage_eq hf hb ha hi hh] with z hz
  rw [hz, norm_mul, norm_inv, Real.norm_of_nonneg hh.le, div_eq_inv_mul, two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))
    (inv_pos.mpr hh).le

end JabinWang
