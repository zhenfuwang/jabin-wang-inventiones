import JabinWang.JointConvolutionLimit
import JabinWang.TensorMoment
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Recovering square integrability from periodic tests
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {B : ℝ}

theorem square_test (hi : MemLp p 2 (base N d)) (hf : JointPeriodicTest φ) :
    2 * (∫ x, p x * φ x ∂base N d) ≤
      (∫ x, p x ^ 2 ∂base N d) + ∫ x, φ x ^ 2 ∂base N d := by
  rw [← integral_const_mul, ← integral_add hi.integrable_sq (hf.pow 2).integral]
  exact integral_mono ((hf.weighted (hi.integrable (by norm_num))).const_mul 2)
    (hi.integrable_sq.add (hf.pow 2).integral)
    (fun x => by dsimp only; nlinarith [sq_nonneg (p x - φ x)])

theorem extend_square_test (hi : Integrable p (base N d))
    (h : ∀ φ, JointPeriodicTest φ → 2 * (∫ x, p x * φ x ∂base N d) ≤
      B + ∫ x, φ x ^ 2 ∂base N d) (hf : BoundedObservable φ) :
    2 * (∫ x, p x * φ x ∂base N d) ≤ B + ∫ x, φ x ^ 2 ∂base N d := by
  obtain ⟨u,hu,⟨C,hC⟩,ha⟩ := exists_jointPeriodicTest_seq hf.measurable hf.bounded
  have hl : Tendsto (fun n => ∫ x, p x * u n x ∂base N d) atTop
      (𝓝 (∫ x, p x * φ x ∂base N d)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖p x‖ * C)
      (fun n => ((hu n).weighted hi).1) (hi.norm.mul_const _) (fun n => ?_)
      (ha.mono fun _ hx => hx.const_mul _)
    exact ae_of_all _ fun x => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hC n x)) (norm_nonneg _))
  have hr : Tendsto (fun n => ∫ x, u n x ^ 2 ∂base N d) atTop
      (𝓝 (∫ x, φ x ^ 2 ∂base N d)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C^2)
      (fun n => ((hu n).pow 2).integral.1) (integrable_const _) (fun n => ?_)
      (ha.mono fun _ hx => hx.pow 2)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC n x) _
  exact le_of_tendsto_of_tendsto' (hl.const_mul 2) (hr.const_add B) fun n => h _ (hu n)

/-- The dual estimate first passes to bounded tests. A bounded
truncation of the unknown function then controls its square without
assuming square integrability in advance. -/
theorem square_of_tests (hm : Measurable p) (hi : Integrable p (base N d))
    (h : ∀ φ, JointPeriodicTest φ → 2 * (∫ x, p x * φ x ∂base N d) ≤
      B + ∫ x, φ x ^ 2 ∂base N d) :
    MemLp p 2 (base N d) ∧ (∫ x, p x^2 ∂base N d) ≤ B := by
  let S := fun n : ℕ => {x | |p x| ≤ n}
  have hc : AECover (base N d) atTop S := by
    refine ⟨ae_of_all _ fun x => ?_, fun n => measurableSet_le hm.norm measurable_const⟩
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |p x|)
  have hl (n : ℕ) : IntegrableOn (fun x => p x ^ 2) (S n) (base N d) ∧
      (∫ x in S n, p x^2 ∂base N d) ≤ B := by
    let v := (S n).indicator p
    have hv : BoundedObservable v := by
      refine ⟨hm.indicator (hc.measurableSet _),n,fun x => ?_⟩
      by_cases hx : x ∈ S n
      · simpa only [v, indicator_of_mem hx] using (show |p x| ≤ n from hx)
      simp [v,hx]
    have he : (fun x => p x * v x) = (S n).indicator (fun x => p x ^ 2) := by
      funext x
      by_cases hx : x ∈ S n <;> simp [v,hx,sq]
    have he' : (fun x => v x ^ 2) = (S n).indicator (fun x => p x ^ 2) := by
      funext x
      by_cases hx : x ∈ S n <;> simp [v,hx]
    have hb := extend_square_test hi h hv
    rw [he,he',integral_indicator (hc.measurableSet _)] at hb
    exact ⟨(integrable_indicator_iff (hc.measurableSet _)).mp
      (he ▸ hv.weighted hi), by linarith only [hb]⟩
  have hb := Eventually.of_forall (f := atTop) fun n => (hl n).2
  have hj := hc.integrable_of_integral_bounded_of_nonneg_ae B (fun n => (hl n).1)
    (ae_of_all _ fun _ => sq_nonneg _) hb
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hj,
    le_of_tendsto (hc.integral_tendsto_of_countably_generated hj) hb⟩

theorem square_of_bump (hm : Measurable p) (hi : Integrable p (base N d))
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∫ x, convolve (bump N d n) p x ^ 2 ∂base N d) ≤ B + ε) :
    MemLp p 2 (base N d) ∧ (∫ x, p x^2 ∂base N d) ≤ B := by
  apply square_of_tests hm hi
  intro φ hf
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto ((test_limit hi hf).const_mul 2)
  filter_upwards [h ε hε] with n hn
  have hq := (spatial_top (convolve_test (bump_test N d n) hi)).mono_exponent (p := 2) le_top
  exact (square_test hq hf).trans ((add_le_add hn le_rfl).trans_eq (add_right_comm _ _ _))

theorem centered_square_of_bump (hm : Measurable p) (hi : Integrable p (base N d))
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∫ x, (convolve (bump N d n) p x - 1)^2 ∂base N d) ≤ B + ε) :
    MemLp p 2 (base N d) ∧ (∫ x, (p x - 1)^2 ∂base N d) ≤ B := by
  have hb (ε) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (∫ x, convolve (bump N d n) (p - fun _ => 1) x ^ 2 ∂base N d) ≤ B + ε := by
    filter_upwards [h ε hε] with n hn
    rw [convolve_sub (bump_test N d n) hi (integrable_const _),convolve_one]
    exact hn
  have hs := square_of_bump (hm.sub measurable_const) (hi.sub (integrable_const _)) hb
  have hd : MemLp (p - fun _ => 1) 2 (base N d) := hs.1
  exact ⟨by simpa only [sub_add_cancel] using hd.add (memLp_const 1), hs.2⟩

end PeriodicFlow

end JabinWang
