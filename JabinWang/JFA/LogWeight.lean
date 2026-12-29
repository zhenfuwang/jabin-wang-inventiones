import JabinWang.JFA.ShiftedMollifier
import JabinWang.JFA.FloorTilt
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# A log-Lipschitz weight built from an arbitrary probability

The exponential of the negative weight is an average of translated
exponentials. Its mass is independent of the probability. The weight
is nonnegative, grows at most linearly, and can be smoothed with a
bounded error.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
  {m P : Measure E} {L : ℝ}

def decay (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Module.finrank ℝ E : ℝ) + 1

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem decay_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    0 < decay E := by unfold decay; positivity

theorem exp_norm_integrable (m : Measure E) [m.IsAddHaarMeasure] :
    Integrable (fun x : E => Real.exp (-(decay E) * ‖x‖)) m := by
  refine (integrable_one_add_norm (μ := m) (r := decay E)
    (by unfold decay; linarith)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.rpow_def_of_pos (by positivity),
    Real.exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonpos_right
    ((Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖x‖)).trans (by linarith))
    (neg_nonpos.mpr (decay_pos E).le)

def envelope (P : Measure E) (L : ℝ) (x : E) := ∫ y, Real.exp (-L * ‖x-y‖) ∂P

def logWeight (P : Measure E) (L : ℝ) (x : E) := -Real.log (envelope P L x)

variable [IsProbabilityMeasure P]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem envelope_finite (P : Measure E) [IsProbabilityMeasure P] (hL : 0 ≤ L) (x : E) :
    Integrable (fun y => Real.exp (-L * ‖x-y‖)) P := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (norm_nonneg _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem envelope_mem (P : Measure E) [IsProbabilityMeasure P] (hL : 0 ≤ L) (x : E) :
    envelope P L x ∈ Ioc (0:ℝ) 1 := by
  have hi := envelope_finite P hL x
  constructor
  · rw [envelope, integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi]
    simp [Function.support,Real.exp_ne_zero]
  · refine (integral_mono hi (integrable_const (1:ℝ)) fun y => ?_).trans_eq (by simp)
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (norm_nonneg _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem logWeight_diff (P : Measure E) [IsProbabilityMeasure P] (hL : 0 ≤ L) (x y : E) :
    logWeight P L x - logWeight P L y ≤ L * dist x y := by
  have he : envelope P L y ≤ Real.exp (L * dist x y) * envelope P L x := by
    rw [envelope,envelope,← integral_const_mul]
    refine integral_mono (envelope_finite P hL y) ((envelope_finite P hL x).const_mul _) fun z => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hv := mul_le_mul_of_nonneg_left (dist_triangle x y z) hL
    simp only [dist_eq_norm] at hv ⊢
    linarith
  have hh := Real.log_le_log (envelope_mem P hL y).1 he
  rw [Real.log_mul (Real.exp_pos _).ne' (envelope_mem P hL x).1.ne',Real.log_exp] at hh
  unfold logWeight
  linarith

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem logWeight_bound (P : Measure E) [IsProbabilityMeasure P] (hL : 0 ≤ L) (x y : E) :
    dist (logWeight P L x) (logWeight P L y) ≤ L * dist x y := by
  rw [Real.dist_eq,abs_le]
  have hh := logWeight_diff P hL y x
  rw [dist_comm] at hh
  exact ⟨by linarith,logWeight_diff P hL x y⟩

theorem envelope_integrable (m : Measure E) [m.IsAddHaarMeasure]
    (P : Measure E) [IsProbabilityMeasure P] :
    Integrable (envelope P (decay E)) m := by
  let F (z : E × E) := Real.exp (-(decay E) * ‖z.1-z.2‖)
  suffices Integrable F (m.prod P) from this.integral_prod_left
  have hi := exp_norm_integrable m
  rw [integrable_prod_iff' (by unfold F; fun_prop)]
  constructor
  · exact ae_of_all _ fun y => (measurePreserving_sub_right m y).integrable_comp_of_integrable hi
  · let G (x : E) := ‖Real.exp (-(decay E) * ‖x‖)‖
    refine (integrable_const (∫ x, G x ∂m)).congr (ae_of_all _ fun y => ?_)
    exact (integral_sub_right_eq_self G y).symm

theorem logWeight_tail (m : Measure E) [m.IsAddHaarMeasure] (P : Measure E)
    [IsProbabilityMeasure P] :
    ∃ β, TailWeight m (logWeight P (decay E)) β := by
  have hL := (decay_pos E).le
  have hc := (LipschitzWith.of_dist_le_mul (K := ⟨decay E,hL⟩)
    (logWeight_bound P hL)).continuous
  have hi : Integrable (fun x => Real.exp (-logWeight P (decay E) x)) m := by
    simp only [logWeight,neg_neg,Real.exp_log (envelope_mem P hL _).1]
    exact envelope_integrable m P
  exact ⟨_,hc.measurable,fun x => neg_nonneg.mpr
    (Real.log_nonpos (envelope_mem P hL x).1.le (envelope_mem P hL x).2),hi,le_rfl⟩

end
end JabinWang.JFA
