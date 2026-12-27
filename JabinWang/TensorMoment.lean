import JabinWang.TensorIntegral

/-!
# Moments of a sum of one-site observables

Split off one coordinate and integrate the binomial expansion. For a
centered observable of variance one half bounded by one, the second
moment is k/2 and the fourth moment is bounded by k².
-/

namespace JabinWang
open MeasureTheory Finset

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ}

noncomputable def tensorSum (k : ℕ) (φ : X → ℝ) (x : Fin k → X) := ∑ i, φ (x i)

theorem BoundedObservable.tensorSum (h : BoundedObservable φ) (k : ℕ) :
    BoundedObservable (JabinWang.tensorSum k φ) := by
  simpa only [div_one] using BoundedObservable.sum_div
    (f := fun (i : Fin k) (x : Fin k → X) => φ (x i))
    (fun i => h.comp (measurable_pi_apply i)) 1

theorem BoundedObservable.pow (h : BoundedObservable φ) (n : ℕ) :
    BoundedObservable (fun x => φ x ^ n) := by
  obtain ⟨B, hb⟩ := h.bounded
  exact ⟨h.measurable.pow_const _, B ^ n, fun x => (abs_pow _ _).trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (hb x) _)⟩

noncomputable def tensorMoment (μ : Measure X) (φ : X → ℝ) (k n : ℕ) :=
  ∫ x, tensorSum k φ x ^ n ∂Measure.pi fun _ => μ

theorem tensorMoment_succ (μ : Measure X) [IsProbabilityMeasure μ]
    (h : BoundedObservable φ) (k n : ℕ) :
    tensorMoment μ φ (k + 1) n = ∑ j ∈ range (n + 1),
      (∫ x, φ x ^ j ∂μ) * tensorMoment μ φ k (n - j) * (n.choose j : ℝ) := by
  let i : Fin (k + 1) := 0
  let m := Measure.pi (fun _ : Fin k => μ)
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) i).symm
  have ha (z : X × (Fin k → X)) :
      tensorSum (k + 1) φ ((MeasurableEquiv.piFinSuccAbove (fun _ => X) i).symm z) =
        φ z.1 + tensorSum k φ z.2 := by
    simp only [tensorSum, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
  have hi (j) (_ : j ∈ range (n + 1)) : Integrable (fun z : X × (Fin k → X) =>
      φ z.1 ^ j * tensorSum k φ z.2 ^ (n - j) * (n.choose j : ℝ)) (μ.prod m) :=
    (((h.pow j).integrable μ).mul_prod (((h.tensorSum k).pow (n - j)).integrable m)).mul_const _
  unfold tensorMoment
  rw [← he.integral_comp']
  simp only [ha, add_pow]
  rw [integral_finset_sum _ hi]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_prod_mul (fun x => φ x ^ j)
    (fun y => tensorSum k φ y ^ (n - j))]

structure CenteredMode (μ : Measure X) (φ : X → ℝ) : Prop where
  measurable : Measurable φ
  bound : ∀ x, |φ x| ≤ 1
  mean : ∫ x, φ x ∂μ = 0
  second : ∫ x, φ x ^ 2 ∂μ = 1 / 2

namespace CenteredMode

omit [IsProbabilityMeasure μ] in
theorem observable (h : CenteredMode μ φ) : BoundedObservable φ :=
  ⟨h.measurable, 1, h.bound⟩

theorem fourth (h : CenteredMode μ φ) : (∫ x, φ x ^ 4 ∂μ) ≤ 1 / 2 := by
  rw [← h.second]
  refine integral_mono ((h.observable.pow 4).integrable _) ((h.observable.pow 2).integrable _)
    fun x => ?_
  dsimp only
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  have hq := pow_le_pow_left₀ (abs_nonneg _) (h.bound x) 2
  rw [sq_abs, one_pow] at hq
  rw [sq (φ x ^ 2)]
  exact mul_le_of_le_one_right (sq_nonneg _) hq

theorem first_tensor (h : CenteredMode μ φ) (k : ℕ) : tensorMoment μ φ k 1 = 0 := by
  simp only [tensorMoment, tensorSum, pow_one, integral_tensor_sum (h.observable.integrable μ),
    h.mean, mul_zero]

theorem moments (h : CenteredMode μ φ) (k : ℕ) :
    tensorMoment μ φ k 2 = k / 2 ∧ tensorMoment μ φ k 4 ≤ (k : ℝ) ^ 2 := by
  have hzero (m : ℕ) : tensorMoment μ φ m 0 = 1 := by simp [tensorMoment]
  induction k with
  | zero => simp [tensorMoment, tensorSum]
  | succ k ih =>
    constructor
    · rw [tensorMoment_succ μ h.observable]
      norm_num [sum_range_succ, Nat.choose, h.mean, h.second, ih.1, hzero]
      ring
    · rw [tensorMoment_succ μ h.observable]
      norm_num [sum_range_succ, Nat.choose, h.mean, h.second, ih.1, hzero, h.first_tensor]
      linarith [ih.2, h.fourth, Nat.cast_nonneg (α := ℝ) k]

end CenteredMode
end JabinWang
