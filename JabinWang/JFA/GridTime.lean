import JabinWang.JFA.Spacetime

/-!
# Piecewise constant interpolation on a time grid
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {h t T : ℝ} {n : ℕ}

def cell (h t : ℝ) : ℕ := ⌊t / h⌋₊

def node (h : ℝ) (n : ℕ) : ℝ := n * h

@[simp] theorem zero_cell (h : ℝ) : cell h 0 = 0 := by simp [cell]
@[simp] theorem zero_node (h : ℝ) : node h 0 = 0 := by simp [node]

theorem node_succ (h : ℝ) (n : ℕ) : node h (n+1) = node h n + h := by
  simp [node,add_mul]

theorem node_nonneg (hh : 0 < h) (n : ℕ) : 0 ≤ node h n := by
  unfold node
  positivity

theorem node_mono (hh : 0 < h) : Monotone (node h) :=
  fun _ _ hab => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hh.le

theorem cell_mono (hh : 0 < h) : Monotone (cell h) :=
  fun _ _ hab => Nat.floor_mono (div_le_div_of_nonneg_right hab hh.le)

theorem in_cell (hh : 0 < h) (ht : 0 ≤ t) :
    node h (cell h t) ≤ t ∧ t < node h (cell h t + 1) := by
  refine ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le)), ?_⟩
  rw [node,Nat.cast_succ]
  exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)

theorem cell_eq (hh : 0 < h) (ht : t ∈ Ico (node h n) (node h (n+1))) :
    cell h t = n := by
  rw [cell, Nat.floor_eq_iff (div_nonneg ((node_nonneg hh n).trans ht.1) hh.le),
    le_div_iff₀ hh, div_lt_iff₀ hh]
  simpa only [node, Nat.cast_succ, mem_Ico] using ht

theorem measurable_cell (h : ℝ) : Measurable (cell h) :=
  (measurable_id.div_const h).nat_floor

def interpolate {E : Type*} (h : ℝ) (a : ℕ → E) (t : ℝ) := a (cell h t)

theorem time_integrable (hh : 0 < h) (a : ℕ → ℝ) (T : ℝ) :
    IntegrableOn (interpolate h a) (Icc 0 T) := by
  let C := ∑ n ∈ Finset.range (cell h T + 1), |a n|
  have hm : Measurable (interpolate h a) := (Measurable.of_discrete (f := a)).comp (measurable_cell h)
  refine (integrable_const C).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun n => |a n|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (cell_mono hh ht.2)))

theorem grid_integral (hh : 0 < h) (a : ℕ → ℝ) (n : ℕ) :
    (∫ t in 0..node h n, interpolate h a t) = h * ∑ k ∈ Finset.range n, a k := by
  have hi (k) := (intervalIntegrable_iff_integrableOn_Icc_of_le (node_nonneg hh k)).mpr
    (time_integrable hh a (node h k))
  induction n with
  | zero => simp
  | succ n ih =>
    have hle := node_mono hh (Nat.le_succ n)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi n) ((hi n).symm.trans (hi (n+1))),
      ih, Finset.sum_range_succ, mul_add, add_right_inj,
      intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ico]
    calc
      _ = ∫ _ : ℝ in Ico (node h n) (node h (n+1)), a n := by
        apply setIntegral_congr_fun measurableSet_Ico
        exact fun t ht => congrArg a (cell_eq hh ht)
      _ = _ := by
        rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const, node_succ]
        simp

theorem prefix_integral (hh : 0 < h) (ht : 0 ≤ t) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    (∫ s in Icc 0 t, interpolate h a s) ≤ h * ∑ k ∈ Finset.range (cell h t + 1), a k := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    ← grid_integral hh a]
  apply intervalIntegral.integral_mono_interval le_rfl ht (in_cell hh ht).2.le
  · exact ae_of_all _ fun _ => ha _
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (node_nonneg hh _)).mpr
    (time_integrable hh a _)

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {f : ℕ → Y → ℝ}

theorem joint_interpolate (h : ℝ) (hf : ∀ n, Measurable (f n)) :
    Measurable (Function.uncurry (interpolate h f)) :=
  (measurable_from_prod_countable_right (f := Function.uncurry f) hf).comp
    (((measurable_cell h).comp measurable_fst).prodMk measurable_snd)

theorem path_interpolate (h T : ℝ) (hp : ∀ n, Density m (f n)) :
    DensityPath m (interpolate h f) T :=
  ⟨joint_interpolate h fun n => (hp n).measurable,fun _ _ => hp _⟩

theorem integrable_interpolate [SigmaFinite m] (hh : 0 < h) (hf : ∀ n, Measurable (f n))
    (hi : ∀ n, Integrable (f n) m) (T : ℝ) :
    Integrable (Function.uncurry (interpolate h f)) (cylinder m T) := by
  rw [cylinder,integrable_prod_iff (joint_interpolate h hf).aestronglyMeasurable]
  exact ⟨ae_of_all _ fun t => hi (cell h t),time_integrable hh (fun n => ∫ y, ‖f n y‖ ∂m) T⟩

end
end JabinWang.JFA.Split
