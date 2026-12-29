import JabinWang.JFA.ClosedKL
import JabinWang.JFA.ProfileGrowth

/-!
# From smooth to bounded measurable tests on a bounded set

The gradient need not converge pointwise. A common compact cutoff
turns pointwise approximation of tests into approximation in L¹.
The error in the pairing is uniform in the approximating profile.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open Metric JabinWang.Existence
open scoped Topology ContDiff

variable {Y I : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [ν.IsAddHaarMeasure]
    {S : Set Y} {B C : ℝ} {g : Y → ℝ} {u : I → Y → ℝ} {l : Filter I}

theorem local_test_approx (hs : MeasurableSet S) (hb : Bornology.IsBounded S)
    (hg : Measurable g) (hu : ∀ x, |g x| ≤ B) :
    Integrable (S.indicator g) ν ∧ ∃ ψ : ℕ → Y → ℝ,
    (∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n)) ∧
    Tendsto (fun n => ∫ x, |S.indicator g x - ψ n x| ∂ν) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := hb.subset_closedBall 0
  let χ := bump Y (show 0 < |r| + 1 by positivity)
  have hi : Integrable (χ : Y → ℝ) ν :=
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hh x : |S.indicator g x| ≤ B := by
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]; exact hu x
    rw [indicator_of_notMem h,abs_zero]
    exact (abs_nonneg _).trans (hu x)
  have he x : S.indicator g x = S.indicator g x * χ x := by
    by_cases h : x ∈ S
    · have h1 : x ∈ closedBall (0 : Y) χ.rIn :=
        closedBall_subset_closedBall ((le_abs_self r).trans
          (le_add_of_nonneg_right zero_le_one)) (hr h)
      rw [χ.one_of_mem_closedBall h1,mul_one]
    rw [indicator_of_notMem h,zero_mul]
  have hm := hg.indicator hs
  obtain ⟨ψ,hd,hb',hl⟩ := compact_approximation (ν := ν) hm hh
  refine ⟨(hi.bdd_mul hm.aestronglyMeasurable
    ⟨B,fun x => by simpa using hh x⟩).congr (ae_of_all _ fun x => (he x).symm),
    fun n => ψ n * χ,fun n => ⟨(hd n).1.mul χ.contDiff,(hd n).2.mul_right⟩,?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n x => |S.indicator g x - ψ n x * χ x|) (f := fun _ => 0)
    (fun x => (B+B) * |χ x|) (fun n => (hm.sub
      ((hd n).1.continuous.measurable.mul χ.continuous.measurable)).abs.aestronglyMeasurable)
    (hi.abs.const_mul _) (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_abs,he x,← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add (hh x) (hb' n x))) (abs_nonneg _))
    (by
      filter_upwards [hl] with x hx
      simpa only [← he x,sub_self,abs_zero] using
        ((tendsto_const_nhds (x := S.indicator g x)).sub (hx.mul_const (χ x))).abs)
  simpa only [Pi.mul_apply,integral_zero] using h

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y] [ν.IsAddHaarMeasure] in
theorem test_error {f a b : Y → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C)
    (ha : Integrable a ν) (hi : Integrable b ν) :
    dist (∫ x, f x * a x ∂ν) (∫ x, f x * b x ∂ν) ≤ C * ∫ x, |a x - b x| ∂ν := by
  rw [dist_eq_norm,← integral_sub (ha.bdd_mul hf.aestronglyMeasurable ⟨C,hb⟩)
    (hi.bdd_mul hf.aestronglyMeasurable ⟨C,hb⟩),← integral_const_mul]
  refine norm_integral_le_of_norm_le ((ha.sub hi).abs.const_mul _) (ae_of_all _ fun x => ?_)
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (a x - b x)]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)

theorem weak_on_bounded {f : Y → ℝ} (hs : MeasurableSet S) (hb : Bornology.IsBounded S)
    (hu : ∀ i, Measurable (u i)) (hf : Measurable f)
    (hc : ∀ i x, ‖u i x‖ ≤ C) (hd : ∀ x, ‖f x‖ ≤ C)
    (hw : ∀ ψ : Y → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun i => ∫ x, u i x * ψ x ∂ν) l (𝓝 (∫ x, f x * ψ x ∂ν))) :
    Weak (ν.restrict S) l u f := by
  apply weak_of_bounded
  rintro φ hm ⟨B,hB⟩
  obtain ⟨hi,ψ,hψ,ht⟩ := local_test_approx (ν := ν) hs hb hm hB
  have he (v : Y → ℝ) : (∫ x in S, v x * φ x ∂ν) = ∫ x, v x * S.indicator φ x ∂ν := by
    rw [← integral_indicator hs]
    simp only [indicator_mul_right]
  simp_rw [he]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := ((ht.const_mul C).eventually (gt_mem_nhds
    (show C * 0 < ε/3 by linarith))).exists
  have hj := (hψ n).1.continuous.integrable_of_hasCompactSupport (μ := ν) (hψ n).2
  filter_upwards [Metric.tendsto_nhds.mp (hw _ (hψ n).1 (hψ n).2) (ε/3) (by positivity)] with i h
  exact (dist_triangle4 _ (∫ x, u i x * ψ n x ∂ν) (∫ x, f x * ψ n x ∂ν) _).trans_lt (add_lt_of_lt_sub_left
    (by linarith [(test_error (hu i) (hc i) hi hj).trans_lt hn,
      (test_error hf hd hi hj).trans_lt hn,
      dist_comm (∫ x, f x * ψ n x ∂ν) (∫ x, f x * S.indicator φ x ∂ν)]))


end
end JabinWang.JFA.Split
