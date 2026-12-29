import JabinWang.JFA.SliceCost

/-!
# Unbounded observables at a weak density limit

The second moment passes to the limit by bounded truncation. Its
uniform bound then controls the error in the first moment.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal
variable {Y I : Type*} [MeasurableSpace Y] {m : Measure Y} {p f : Y → ℝ}
    {B : ℝ} {u : I → Y → ℝ} {l : Filter I}

theorem top_of_abs {C : ℝ} (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) :
    MemLp f ∞ m := memLp_top_of_bound hf.aestronglyMeasurable C
  (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (hC y))

theorem moment_limit [l.NeBot] (hp : Density m p) (hu : ∀ i, Density m (u i))
    (hw : Weak m l u p) (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hm : ∀ i, Moment m (u i) f B) : Moment m p f B := by
  let g := fun (n : ℕ) y => min (f y) (n : ℝ)
  have htop (n) : MemLp (g n) ∞ m := top_of_abs (hf.min measurable_const)
    (C := n) (fun y => by rw [abs_of_nonneg (le_min (hn y) (by positivity))]; exact min_le_right _ _)
  have hlim : ∀ᵐ y ∂m, Tendsto (fun n => p y * g n y) atTop (𝓝 (p y * f y)) := by
    filter_upwards with y
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f y))] with n hn
    rw [show g n y = f y from min_eq_left hn]
  obtain ⟨hi,hb⟩ := fatou_bound (ν := m) (F := fun n y => p y * g n y)
    (fun n => hp.integrable.mul_of_top_left (htop n))
    (fun n => ae_of_all _ fun y => mul_nonneg (hp.nonneg y) (le_min (hn _) (by positivity)))
    (hp.measurable.mul hf) hlim (B := B) (fun n =>
      le_of_tendsto' (hw (g n) (htop n)) (fun i =>
        (integral_mono ((hu i).integrable.mul_of_top_left (htop n)) (hm i).integrable
          (fun y => mul_le_mul_of_nonneg_left (min_le_left _ _) ((hu i).nonneg y))).trans
            (hm i).bound))
  exact ⟨hi,hb⟩

private def cut (a : ℝ) (f : Y → ℝ) := {y | |f y| ≤ a}.indicator f

private theorem cut_top (hf : Measurable f) {a : ℝ} (ha : 0 < a) :
    MemLp (cut a f) ∞ m := by
  refine top_of_abs (hf.indicator (measurableSet_le hf.abs measurable_const))
    (C := a) fun y => ?_
  by_cases hy : |f y| ≤ a
  · simp [cut,hy]
  simp [cut,hy,ha.le]

private theorem cut_error (hp : Density m p) (hf : Measurable f)
    (hi : Integrable (fun y => p y * f y) m)
    (hm : Moment m p (fun y => f y ^ 2) B) {a : ℝ} (ha : 0 < a) :
    |(∫ y, p y * f y ∂m) - ∫ y, p y * cut a f y ∂m| ≤ B / a := by
  have hi' : Integrable (fun y => p y * cut a f y) m :=
    hp.integrable.mul_of_top_left (cut_top hf ha)
  rw [← integral_sub hi hi']
  refine abs_integral_le_integral_abs.trans ?_
  have he (y) : |p y * f y - p y * cut a f y| ≤ p y * f y^2 / a := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hp.nonneg y), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg y)
    by_cases hy : |f y| ≤ a
    · simp only [cut,indicator_of_mem (show y ∈ {x | |f x| ≤ a} from hy),sub_self,abs_zero]
      positivity
    rw [cut,indicator_of_notMem (show y ∉ {x | |f x| ≤ a} from hy),sub_zero,le_div_iff₀ ha]
    exact (mul_le_mul_of_nonneg_left (not_le.mp hy).le (abs_nonneg _)).trans_eq
      (by rw [← sq,sq_abs])
  refine (integral_mono (hi.sub hi').abs
    (hm.integrable.div_const a) he).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hm.bound ha.le

theorem correction_tendsto {G : Weighting m} (hp : Density m p)
    (hu : ∀ i, Density m (u i)) (hw : Weak m l u p)
    (hm : ∀ i, Moment m (u i) G.logSq B) (h : Moment m p G.logSq B) :
    Tendsto (fun i => correction G (u i)) l (𝓝 (correction G p)) := by
  have hB := h.nonneg hp G.logSq_nonneg
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let a := (3 * B + 1) / ε
  have ha : 0 < a := by unfold a; positivity
  have hb : B/a < ε/3 := by
    rw [div_lt_iff₀ ha]
    unfold a
    field_simp
    linarith
  have hf := G.measurable.log
  filter_upwards [Metric.tendsto_nhds.mp (hw _ (cut_top hf ha)) (ε/3) (by positivity)] with i hi
  have h1 := cut_error (hu i) hf ((hm i).log_integrable (hu i)) (hm i) ha
  have h2 := cut_error hp hf (h.log_integrable hp) h ha
  rw [Real.dist_eq,abs_lt] at hi
  rw [Real.dist_eq,abs_lt]
  unfold correction
  constructor <;> linarith only [hi,abs_le.mp h1,abs_le.mp h2,hb]

end
end JabinWang.JFA.Split
