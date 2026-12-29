import JabinWang.JFA.InitialFamily

/-!
# Finite absolute entropy for the one-particle initial law

On infinite volume the essential upper bound alone controls only the
positive part. A positive power moment controls the other part through
comparison with a polynomial probability density. The same argument
applies on a fundamental strip by domination of measures.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

open Split

private theorem pointwise_entropy {x y B : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hb : x ≤ B) :
    |x * Real.log x| ≤ x * B + |x * Real.log y| + y := by
  rcases hx.eq_or_lt with he|hx
  · rw [← he]; simpa using hy.le
  have ha := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at ha
  have hu := mul_le_mul_of_nonneg_left ha hx.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne'] at hu
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hx.le
  have hn := mul_le_mul_of_nonneg_left hb hx.le
  apply abs_le.mpr
  constructor
  · nlinarith only [hu,neg_le_abs (x * Real.log y),hx,mul_nonneg hx.le (hx.le.trans hb)]
  · nlinarith only [ht,hn,hx,abs_nonneg (x * Real.log y),hy]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {μ ν : Measure (Phase V)} [ν.IsAddHaarMeasure] {f : Phase V → ℝ} {r : ℝ}

theorem Density.entropy_of_moment (hf : Density μ f) (hm : μ ≤ ν)
    (hb : MemLp f ∞ ν) (hr : 0 < r) (hi : Integrable (phaseMoment r) (lawOfDensity μ f)) :
    Integrable (fun z => f z * Real.log (f z)) μ := by
  obtain ⟨B,_,hB⟩ := essential_norm_bound (hb.mono_measure hm)
  obtain ⟨G,hG,C,hC,hg⟩ := polynomial_base hf hm hr
  have he (z : Phase V) : 1 + ‖z‖^(2*r) ≤ phaseMoment r z := by
    rw [Prod.norm_def,phaseMoment]
    rcases max_choice ‖z.1‖ ‖z.2‖ with h|h
    · rw [h]; exact le_add_of_nonneg_right (by positivity)
    rw [h,add_assoc]
    exact add_le_add le_rfl (le_add_of_nonneg_left (by positivity))
  have hmom : Moment μ f (phaseMoment r) (∫ z, f z * phaseMoment r z ∂μ) :=
    ⟨(hf.weighted _).mp hi,le_rfl⟩
  have hl := (hmom.dominate hf G.logSq_measurable G.logSq_nonneg hC
    (fun z => (hg z).trans (mul_le_mul_of_nonneg_right (he z) hC))).log_integrable hf
  refine (((hf.integrable.mul_const B).add hl.abs).add hG.integrable).mono'
    (hf.measurable.mul hf.measurable.log).aestronglyMeasurable ?_
  filter_upwards [hB] with z hz
  exact pointwise_entropy (hf.nonneg z) (G.positive z) ((le_abs_self _).trans hz)


end
end JabinWang.JFA
