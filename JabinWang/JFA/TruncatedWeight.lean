import JabinWang.JFA.SchemeTrace

/-!
# Tightness without a moment assumption

The minimum of a scaled Lyapunov function and one obeys the same
step inequalities. Its expectation under any fixed initial law goes
to zero as the scale decreases, even if the full moment is infinite.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

variable {J Y : Type*} [MeasurableSpace Y] {m : Measure Y} {f p : Y → ℝ}
    {A B C h r : ℝ}

def truncated (r : ℝ) (f : Y → ℝ) (y : Y) := min (r * f y) 1

omit [MeasurableSpace Y] in
theorem truncated_nonneg (hr : 0 ≤ r) (hf : ∀ y, 0 ≤ f y) (y : Y) :
    0 ≤ truncated r f y := le_min (mul_nonneg hr (hf y)) zero_le_one

theorem truncated_moment (hp : Density m p) (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hr : 0 ≤ r) : Moment m p (truncated r f) (observe m p (truncated r f)) := by
  refine ⟨weighted_top hp ((measurable_const.mul hf).min measurable_const) (C := 1) ?_,le_rfl⟩
  intro y
  rw [abs_of_nonneg (truncated_nonneg hr hn y)]
  exact min_le_right _ _

theorem truncated_limit (hp : Density m p) (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) :
    Tendsto (fun n => observe m p (truncated (mesh n) f)) atTop (𝓝 0) := by
  have ht (y) : Tendsto (fun n => p y * truncated (mesh n) f y) atTop (𝓝 0) := by
    simpa [truncated] using
      (((mesh_zero.mul_const (f y)).min (tendsto_const_nhds (x := (1:ℝ)))).const_mul (p y))
  have hi n := (truncated_moment hp hf hn (mesh_pos n).le).integrable
  have hb n y : ‖p y * truncated (mesh n) f y‖ ≤ p y := by
    rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg _) (truncated_nonneg (mesh_pos n).le hn _))]
    exact mul_le_of_le_one_right (hp.nonneg _) (min_le_right _ _)
  simpa only [integral_zero,observe] using tendsto_integral_of_dominated_convergence p
    (fun n => (hi n).aestronglyMeasurable) hp.integrable
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ ht)

theorem min_scale {a b k : ℝ} (hk : 1 ≤ k) (ha : a ≤ b*k) :
    min a 1 ≤ min b 1 * k := by
  rcases min_choice b 1 with h | h
  · rw [h]
    exact (min_le_left _ _).trans ha
  rw [h,one_mul]
  exact (min_le_right _ _).trans hk

theorem tail_of_moment {s : Set Y} (hs : MeasurableSet s) (hp : Density m p)
    (hn : ∀ y, 0 ≤ f y) (hm : Moment m p f B) (h : ∀ᵐ y ∂m, y ∈ s → 1 ≤ f y) :
    (∫ y in s, p y ∂m) ≤ B := by
  rw [← integral_indicator hs]
  refine (integral_mono_ae (hp.integrable.indicator hs) hm.integrable ?_).trans hm.bound
  filter_upwards [h] with y hy
  by_cases he : y ∈ s
  · rw [indicator_of_mem he]
    exact le_mul_of_one_le_right (hp.nonneg y) (hy he)
  rw [indicator_of_notMem he]
  exact mul_nonneg (hp.nonneg _) (hn _)

variable [Fintype J] [DecidableEq J] {R : Rule m J}

theorem Lyapunov.truncate (L : Lyapunov R h f C A) (hh : 0 < h) (hr : 0 ≤ r) :
    Lyapunov R h (truncated r f) C A := by
  refine ⟨(measurable_const.mul L.measurable).min measurable_const,
    truncated_nonneg hr L.nonneg,?_,?_,L.first,L.second⟩
  · intro p hp y
    let u := fun σ => f ((R.kick p hp σ).fwd y)
    have he : (𝔼 σ, min (r * u σ) 1) ≤ min (r * (𝔼 σ, u σ)) 1 := by
      refine le_min ?_ ?_
      · rw [Finset.mul_expect]
        exact Finset.expect_le_expect fun _ _ => min_le_left _ _
      exact (Finset.expect_le_expect fun _ _ => min_le_right _ _).trans_eq
        (Fintype.expect_const _)
    refine he.trans (min_scale (Real.one_le_exp (mul_nonneg L.first hh.le)) ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.velocity p hp y) hr
  · intro y
    refine min_scale (Real.one_le_exp (mul_nonneg L.second hh.le)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.streaming y) hr


end
end JabinWang.JFA.Split
