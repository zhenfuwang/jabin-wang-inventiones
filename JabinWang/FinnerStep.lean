import JabinWang.LogMoment

/-!
# One coordinate in the generalized Hölder inequality

For a fixed coordinate, k of the tests can depend on it. Subtract the
individual log moments. The exponentials of the centered observables
have integral one, so finite Jensen controls their geometric mean.
-/

namespace JabinWang
open MeasureTheory Real Finset Function

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
  {N k : ℕ} {s : Finset ι} {μ : Measure X} [IsProbabilityMeasure μ]

theorem logMoment_const (μ : Measure X) [IsProbabilityMeasure μ] (b : ℝ) :
    logMoment μ (fun _ => b) = b := by
  simp [logMoment]

omit [Fintype ι] in
theorem exp_mean_le (hk : 0 < k) (hs : s.card = k) (u : ι → ℝ) :
    exp ((∑ a ∈ s, u a) / k) ≤ (∑ a ∈ s, exp (u a)) / k := by
  have hw : ∑ _ ∈ s, (k : ℝ)⁻¹ = 1 := by
    simp [hs, hk.ne']
  have h := convexOn_exp.map_sum_le (p := u) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg k))
    hw (fun _ _ => trivial)
  simpa only [smul_eq_mul, ← mul_sum, div_eq_inv_mul] using h

theorem integral_exp_mean_le (hk : 0 < k) (hs : s.card = k) {f : ι → X → ℝ}
    (hf : ∀ a, BoundedObservable (f a))
    (hoff : ∀ a ∉ s, ∃ c, ∀ x, f a x = c) :
    (∫ x, exp ((∑ a, f a x) / k) ∂μ) ≤ exp ((∑ a, logMoment μ (f a)) / k) := by
  let m := fun a => logMoment μ (f a)
  let C := (∑ a, m a) / k
  let g := fun a x => f a x - m a
  have hg (a) : BoundedObservable (g a) := (hf a).sub_const _
  have hmean (a) : ∫ x, exp (g a x) ∂μ = 1 := by
    simp only [g, exp_sub, integral_div, m, (hf a).exp_logMoment μ]
    exact div_self (integral_exp_pos ((hf a).exponential.integrable μ)).ne'
  have hpoint (x) : exp ((∑ a, g a x) / k) ≤ (∑ a ∈ s, exp (g a x)) / k := by
    have he : (∑ a, g a x) = ∑ a ∈ s, g a x := by
      refine (sum_subset (subset_univ s) ?_).symm
      intro a _ ha
      obtain ⟨b, hb⟩ := hoff a ha
      simp [g, m, funext hb, logMoment_const]
    rw [he]
    exact exp_mean_le hk hs (fun a => g a x)
  have hi (a) (_ : a ∈ s) := (hg a).exponential.integrable μ
  have hb := integral_mono ((BoundedObservable.sum_div hg k).exponential.integrable μ)
    ((integrable_finset_sum s hi).div_const k) hpoint
  rw [integral_div, integral_finset_sum _ hi] at hb
  simp only [hmean] at hb
  simp only [g, sum_sub_distrib, sub_div, exp_sub, integral_div] at hb
  refine (div_le_one (exp_pos C)).mp ?_
  exact hb.trans_eq (by simp [hs, hk.ne'])

/-- Averaging one coordinate in each test increases the log moment of
the weighted sum. Tests outside s are constant in that coordinate. -/
theorem logMoment_step (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin N)
    (hk : 0 < k) (hs : s.card = k) {f : ι → (Fin N → X) → ℝ}
    (hf : ∀ a, BoundedObservable (f a))
    (hoff : ∀ a ∉ s, ∀ x y, f a (update x i y) = f a x) :
    logMoment (Measure.pi fun _ => μ) (fun x => (∑ a, f a x) / k) ≤
    logMoment (Measure.pi fun _ => μ) (fun x => (∑ a, logAverage μ i (f a) x) / k) := by
  have hi := (BoundedObservable.sum_div hf k).exponential.integrable (Measure.pi fun _ => μ)
  have hj := (BoundedObservable.sum_div (fun a => (hf a).average μ i) k).exponential.integrable
    (Measure.pi fun _ => μ)
  refine log_le_log (integral_exp_pos hi) (integral_le_of_update μ i hi hj ?_)
  intro x
  simp only [logAverage_update, integral_const, measureReal_univ_eq_one, one_smul]
  exact integral_exp_mean_le hk hs (fun a => (hf a).comp (measurable_update x (a := i)))
    (fun a ha => ⟨_, hoff a ha x⟩)

end JabinWang
