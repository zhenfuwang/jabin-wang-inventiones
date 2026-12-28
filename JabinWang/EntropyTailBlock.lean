import JabinWang.EntropyDual

/-!
# High-expectation tests when an exponential moment is infinite
-/

namespace JabinWang

open MeasureTheory Filter Real Set
open scoped ENNReal Topology

noncomputable section

namespace EntropyTests

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g p q : X → ℝ}
  {t a b ε : ℝ} {v : ℕ → X → ℝ}

variable [IsProbabilityMeasure μ]

theorem large_truncation (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : ¬ Integrable g μ) (B : ℝ) :
    ∃ n : ℕ, B < ∫ x, min (g x) (n:ℝ) ∂μ := by
  by_contra! h
  apply hi
  refine (fatou_bound (F := fun n x => min (g x) (n:ℝ)) (fun n => ?_)
    (fun n => ae_of_all _ fun x => le_min (hn x) (Nat.cast_nonneg n)) hg ?_ h).1
  · exact Integrable.of_bound (hg.min measurable_const).aestronglyMeasurable n
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (le_min (hn x) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
  refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))] with n hn
  exact (min_eq_left hn).symm

/-- A nonnegative test with unit expectation against the observable,
small integral and a pointwise exponential bound. -/
structure Block (μ : Measure X) (g : X → ℝ) (t : ℝ) (p : X → ℝ) : Prop where
  measurable : Measurable p
  nonneg : ∀ x, 0 ≤ p x
  upper : ∀ x, p x ≤ t * Real.exp (t * g x)
  integrable : Integrable p μ
  mass : (∫ x, p x ∂μ) ≤ t
  product : Integrable (fun x => p x * g x) μ
  unit : (∫ x, p x * g x ∂μ) = 1

def excess (t : ℝ) (g : X → ℝ) (x : X) :=
  max (Real.exp (t * g x) - Real.exp 1) 0

theorem excess_measurable (t : ℝ) (hg : Measurable g) : Measurable (excess t g) :=
  (((measurable_const.mul hg).exp.sub measurable_const).max measurable_const)

theorem excess_diverges (hg : Measurable g)
    (h : ¬ Integrable (fun x => Real.exp (t * g x)) μ) : ¬ Integrable (excess t g) μ := by
  intro hi
  refine h ((hi.add (integrable_const (Real.exp 1))).mono'
    (measurable_const.mul hg).exp.aestronglyMeasurable (ae_of_all _ fun x => ?_))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Pi.add_apply]
  exact sub_le_iff_le_add.mp (le_max_left _ _)

omit [MeasurableSpace X] in
theorem excess_support (t : ℝ) (g : X → ℝ) (n : ℕ) (x : X) :
    min (excess t g x) (n:ℝ) ≤ t * (min (excess t g x) (n:ℝ) * g x) := by
  by_cases h : t * g x ≤ 1
  · simp [excess,max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr h))]
  have hn : 0 ≤ min (excess t g x) (n:ℝ) :=
    le_min (le_max_right _ _) (Nat.cast_nonneg _)
  have he := mul_le_mul_of_nonneg_left (le_of_not_ge h) hn
  linarith

theorem block_exists (hg : Measurable g) (hi : Integrable g μ)
    (ht : 0 < t) (hle : t ≤ 1) (h : ¬ Integrable (fun x => Real.exp (t * g x)) μ) :
    ∃ p, Block μ g t p := by
  obtain ⟨n,hn⟩ := large_truncation (excess_measurable t hg)
    (fun _ => le_max_right _ _) (excess_diverges hg h) t⁻¹
  let v (x) := min (excess t g x) (n:ℝ)
  have hv : Measurable v := (excess_measurable t hg).min measurable_const
  have h₀ (x) : 0 ≤ v x := le_min (le_max_right _ _) (Nat.cast_nonneg n)
  have hb (x) : ‖v x‖ ≤ n := by
    rw [Real.norm_of_nonneg (h₀ _)]
    exact min_le_right _ _
  have hv' := Integrable.of_bound (μ := μ) hv.aestronglyMeasurable n (ae_of_all _ hb)
  have hw := hi.bdd_mul hv.aestronglyMeasurable ⟨n,hb⟩
  let R := ∫ x, v x * g x ∂μ
  have hm : (∫ x, v x ∂μ) ≤ t*R := by
    unfold R
    rw [← integral_const_mul]
    exact integral_mono hv' (hw.const_mul _) (excess_support t g n)
  have hr : t⁻¹ < t*R := hn.trans_le hm
  have hR : 0 < R := pos_of_mul_pos_right ((inv_pos.mpr ht).trans hr) ht.le
  have hr' : R⁻¹ ≤ t := by
    rw [inv_le_comm₀ hR ht]
    exact hr.le.trans (mul_le_of_le_one_left hR.le hle)
  have he (x) : R⁻¹ * v x * g x = R⁻¹ * (v x * g x) := mul_assoc _ _ _
  refine ⟨fun x => R⁻¹ * v x,measurable_const.mul hv,
    fun x => mul_nonneg (by positivity) (h₀ x),fun x => ?_,hv'.const_mul _,?_,?_,?_⟩
  · have hvx : v x ≤ Real.exp (t*g x) := (min_le_left _ _).trans
      (max_le (sub_le_self _ (Real.exp_pos _).le) (Real.exp_pos _).le)
    exact mul_le_mul hr' hvx (h₀ x) ht.le
  · rw [integral_const_mul,inv_mul_le_iff₀ hR,mul_comm R]
    exact hm
  · simp_rw [he]
    exact hw.const_mul _
  simp_rw [he,integral_const_mul]
  exact inv_mul_cancel₀ hR.ne'

end EntropyTests

end

end JabinWang
