import JabinWang.TimeAverageMoment
import JabinWang.IteratedApproximation

/-!
# Two-stage weighted limits for the derivatives of the test

The Hessian has a local exponential moment at both stages. For the time
derivative, only one summand needs this moment before time averaging.
An integrable spatial envelope controls the remainder under the particle
law. At any fixed averaging length the whole derivative is bounded, so
smooth convolution can then be used in the weighted space.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {d N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {t : ℝ}
  {h : ℕ → ℝ} {f a p : ℝ × Cell d → ℝ} {b : Cell d → ℝ}

/-- An essential bound gives a local exponential moment on the cover. -/
theorem HasLocalExpMoment.of_ae_bound (hm : Measurable f)
    (hb : ∃ C : ℝ, ∀ᵐ z ∂cellTimeVolume d, ‖f z‖ ≤ C) : HasLocalExpMoment f := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨hm, 1, zero_lt_one, (locallyIntegrable_const (Real.exp C)).mono
    (measurable_const.mul (continuous_abs.measurable.comp hm)).exp.aestronglyMeasurable ?_⟩
  filter_upwards [hC] with z hz
  simpa only [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.exp_le_exp,
    Real.norm_eq_abs] using (show |f z| ≤ C by rwa [← Real.norm_eq_abs])

/-- An entry of the spatial Hessian can be averaged and then mollified
in the time-position marginal of any fixed particle. -/
theorem iterated_hessian_limit (i : Fin N) (hh : ∀ n, h n ∈ Ioc 0 1)
    (htend : Tendsto h atTop (𝓝 0)) (hf : HasLocalExpMoment f)
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hi : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (he : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi (fun _ : Fin N => torusVolume d)))) :
    IteratedApproximation ((particleLaw (Measure.pi fun _ => torusVolume d) ρ t).map
      (timePosition i)) 1 (fun n => smoothSeq (cellTimeVolume d) (timeAverage (h n) f)) f := by
  refine ⟨_, timeAverage_weighted i hh htend hf hp hi he, fun n => ?_⟩
  have hx := hf.timeAverage (hh n).1
  exact smoothSeq_weighted i hx.locallyIntegrable hx hp hi he

/-- It suffices to know convergence of the averaged material term.
The drift remainder is dominated by the same spatial envelope at all
averaging lengths. -/
theorem iterated_time_limit_of_average (i : Fin N) (hh : ∀ n, h n ∈ Ioc 0 1)
    (htend : Tendsto h atTop (𝓝 0))
    (ha : Measurable a) (hal : LocallyIntegrable a (cellTimeVolume d))
    (havg : ∀ n, ∃ C : ℝ, ∀ᵐ z ∂cellTimeVolume d, ‖timeAverage (h n) a z‖ ≤ C)
    (hpm : Measurable p) (hpl : LocallyIntegrable p (cellTimeVolume d))
    (hw : LpApproximation ((particleLaw (Measure.pi fun _ => torusVolume d) ρ t).map
      (timePosition i)) 1 (fun n => timeAverage (h n) p) p)
    (hb : ∀ᵐ z ∂cellTimeVolume d, ‖a z - p z‖ ≤ b z.2)
    (hbi : Integrable (fun z => b z.2)
      ((particleLaw (Measure.pi fun _ => torusVolume d) ρ t).map (timePosition i)))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hi : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (he : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi (fun _ : Fin N => torusVolume d)))) :
    IteratedApproximation ((particleLaw (Measure.pi fun _ => torusVolume d) ρ t).map
      (timePosition i)) 1 (fun n => smoothSeq (cellTimeVolume d) (timeAverage (h n) a)) a := by
  let μ := (particleLaw (Measure.pi fun _ => torusVolume d) ρ t).map (timePosition i)
  have hac : μ ≪ cellTimeVolume d := timePosition_ac ρ t i
  have hm : Measurable (a - p) := ha.sub hpm
  have hl : LocallyIntegrable (a - p) (cellTimeVolume d) := hal.sub hpl
  have ht : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall fun n => (hh n).1⟩
  have hrem : LpApproximation μ 1 (fun n => timeAverage (h n) (a - p)) (a - p) := by
    refine LpApproximation.of_dominated one_ne_zero (by simp)
      (fun n => (timeAverage_measurable hm (h n)).aestronglyMeasurable)
      (memLp_one_iff_integrable.mpr hbi) (fun n => ?_) ?_
    · exact hac.ae_le (timeAverage_mono_bound (f := a - p) hb (hh n).1)
    · exact hac.ae_le ((timeAverage_ae hm hl).mono fun _ hz => hz.comp ht)
  have hsum := hrem.add_one hw
  rw [sub_add_cancel] at hsum
  refine ⟨_, hsum, fun n => ?_⟩
  have hg := HasLocalExpMoment.of_ae_bound (timeAverage_measurable ha (h n)) (havg n)
  refine (smoothSeq_weighted i hg.locallyIntegrable hg hp hi he).congr_limit ?_
  have heq := timeAverage_add hm hl hpm hpl (h n)
  rw [sub_add_cancel] at heq
  exact hac.ae_le heq

/-- For the time derivative, first separate the exponential part from
the part controlled by a spatial envelope. Additivity of time averaging
identifies this sum with the limit of the smooth approximants. -/
theorem iterated_time_limit (i : Fin N) (hh : ∀ n, h n ∈ Ioc 0 1)
    (htend : Tendsto h atTop (𝓝 0))
    (ha : Measurable a) (hal : LocallyIntegrable a (cellTimeVolume d))
    (havg : ∀ n, ∃ C : ℝ, ∀ᵐ z ∂cellTimeVolume d, ‖timeAverage (h n) a z‖ ≤ C)
    (hx : HasLocalExpMoment p) (hb : ∀ᵐ z ∂cellTimeVolume d, ‖a z - p z‖ ≤ b z.2)
    (hbi : Integrable (fun z => b z.2)
      ((particleLaw (Measure.pi fun _ => torusVolume d) ρ t).map (timePosition i)))
    (hp : ∀ s x, 0 ≤ ρ s x)
    (hi : Integrable (Function.uncurry ρ)
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi (fun _ : Fin N => torusVolume d))))
    (he : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
      ((volume.restrict (Ioc 0 t)).prod (Measure.pi (fun _ : Fin N => torusVolume d)))) :
    IteratedApproximation ((particleLaw (Measure.pi fun _ => torusVolume d) ρ t).map
      (timePosition i)) 1 (fun n => smoothSeq (cellTimeVolume d) (timeAverage (h n) a)) a :=
  iterated_time_limit_of_average i hh htend ha hal havg hx.1 hx.locallyIntegrable
    (timeAverage_weighted i hh htend hx hp hi he) hb hbi hp hi he

end JabinWang
