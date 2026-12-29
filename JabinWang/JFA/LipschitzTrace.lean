import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration of an almost everywhere derivative on a finite interval

For a Lipschitz path, a sliding integral has two expressions for its
derivative. This proves the endpoint identity and gives integrability
even if the prescribed speed is specified only almost everywhere.
-/

namespace JabinWang.JFA

open MeasureTheory Set Filter
open scoped NNReal Topology

variable {f g : ℝ → ℝ} {L : ℝ≥0} {T : ℝ}

theorem lipschitz_trace (hf : LipschitzWith L f) (hT : 0 ≤ T)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt f (g t) t) :
    IntegrableOn g (Icc 0 T) ∧ (∫ t in Icc 0 T, g t) = f T - f 0 := by
  have hc := hf.continuous
  have ha := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun s t => f (t+s)) (x₀ := (0 : ℝ)) (bound := fun _ => (L : ℝ))
    (μ := volume.restrict (Icc (0 : ℝ) T)) one_pos
    (Eventually.of_forall fun s => (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by simpa using hc.integrableOn_Icc (a := (0 : ℝ)) (b := T) (μ := volume))
    ((measurable_deriv f).aestronglyMeasurable.congr (hd.mono fun _ ht => ht.deriv))
    (ae_of_all _ fun t => by
      rw [Real.nnabs_coe]
      exact (LipschitzWith.of_dist_le_mul (K := L) (f := fun s => f (t+s)) fun a b => by
        simpa using hf.dist_le_mul (t+a) (t+b)).lipschitzOnWith)
    (integrable_const _)
    (by
      filter_upwards [hd] with t ht
      have hh : HasDerivAt f (g t) (t+0) := by simpa using ht
      simpa [Function.comp_def] using hh.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add t))
  have hr (b : ℝ) := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 b) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hb := (hr (T+0)).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add T)
  have he : (fun s => ∫ t in Icc (0 : ℝ) T, f (t+s)) =
      fun s => (∫ x in (0 : ℝ)..T+s, f x) - ∫ x in (0 : ℝ)..s, f x := by
    funext s
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_comp_add_right,zero_add,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have h := ha.2
  rw [he] at h
  refine ⟨ha.1,?_⟩
  simpa using h.unique (hb.sub (hr 0))

theorem lipschitz_on_trace (hf : LipschitzOnWith L f (Icc 0 T)) (hT : 0 ≤ T)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt f (g t) t) :
    IntegrableOn g (Icc 0 T) ∧ (∫ t in Icc 0 T, g t) = f T - f 0 := by
  obtain ⟨F,hF,he⟩ := hf.extend_real
  rw [he (left_mem_Icc.mpr hT), he (right_mem_Icc.mpr hT)]
  refine lipschitz_trace hF hT ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hd ⊢
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with t ht hm
  exact ht.congr_of_eventuallyEq (he.symm.eventuallyEq_of_mem (Icc_mem_nhds hm.1 hm.2))

end JabinWang.JFA
