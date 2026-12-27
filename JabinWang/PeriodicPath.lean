import JabinWang.ConfigurationCalculus
import JabinWang.CompactAverage

/-!
# Differentiating the squared norm of a regularized density
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {u v w z : ℝ → Config N d → ℝ}

noncomputable def normSq (p : Config N d → ℝ) := ∫ x, p x ^ 2 ∂base N d

noncomputable def slope (p q : Config N d → ℝ) := ∫ x, 2 * p x * q x ∂base N d

theorem normSq_nonneg (p : Config N d → ℝ) : 0 ≤ normSq p :=
  integral_nonneg fun _ => sq_nonneg _

/-- An auxiliary smooth spatial path and its time derivative. The bounds
may depend on the smoothing scale. They are only used to pass through
the spatial integral at a fixed scale. -/
structure Path (u v : ℝ → Config N d → ℝ) (T : ℝ) : Prop where
  spatial : ∀ s ∈ Icc 0 T, JointPeriodicTest (u s)
  speed : ∀ s ∈ Icc 0 T, JointPeriodicTest (v s)
  continuous : ∀ x, ContinuousOn (fun s => u s x) (Icc 0 T)
  derivative : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun t => u t x) (v s x) s
  bound : ∃ C, ∀ s ∈ Icc 0 T, ∀ x, |u s x| ≤ C ∧ |v s x| ≤ C

namespace Path

theorem one (N d : ℕ) (T : ℝ) :
    Path (fun _ _ => 1) (fun _ _ => 0 : ℝ → Config N d → ℝ) T :=
  ⟨fun _ _ => .const _, fun _ _ => .const _,fun _ => continuousOn_const,
    fun _ _ _ => hasDerivAt_const _ _, 1, fun _ _ _ => by norm_num⟩

theorem shift (h : Path u v T) (a : Config N d) :
    Path (fun s x => u s (x+a)) (fun s x => v s (x+a)) T := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨fun s hs => (h.spatial s hs).shift _,fun s hs => (h.speed s hs).shift _,
    fun _ => h.continuous _,fun s hs _ => h.derivative s hs _,C,fun s hs _ => hC s hs _⟩

theorem sub (h : Path u v T) (h' : Path w z T) :
    Path (fun s x => u s x - w s x) (fun s x => v s x - z s x) T := by
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨D,hD⟩ := h'.bound
  refine ⟨fun s hs => (h.spatial s hs).sub (h'.spatial s hs),
    fun s hs => (h.speed s hs).sub (h'.speed s hs),
    fun x => (h.continuous x).sub (h'.continuous x),
    fun s hs x => (h.derivative s hs x).sub (h'.derivative s hs x), C+D, ?_⟩
  intro s hs x
  exact ⟨(abs_sub _ _).trans (add_le_add (hC s hs x).1 (hD s hs x).1),
    (abs_sub _ _).trans (add_le_add (hC s hs x).2 (hD s hs x).2)⟩

theorem normSq_continuous (h : Path u v T) :
    ContinuousOn (fun s => normSq (u s)) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := h.bound
  intro s hs
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C^2) ?_ ?_
    (integrable_const _) (ae_of_all _ fun x => ((h.continuous x s hs).tendsto.pow 2))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((h.spatial t ht).pow 2).integral.1
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC t ht x).1 _

theorem normSq_derivative (h : Path u v T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => normSq (u s)) (slope (u t) (v t)) t := by
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds ht)
  have hh := Ioo_subset_Icc_self ht
  have hf := h.spatial t hh
  have hg := h.speed t hh
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := base N d)
    (F := fun s x => u s x ^ 2) (F' := fun s x => 2 * u s x * v s x) hδ ?_
    (hf.pow 2).integral ((((JointPeriodicTest.const 2).mul hf).mul hg).integral.1)
    ?_ (integrable_const (2*C*C)) ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using ((h.spatial s hs).pow 2).integral.1
  · refine ae_of_all _ fun x s hs => ?_
    obtain ⟨ha,hb⟩ := hC s (Ioo_subset_Icc_self (hd hs)) x
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (abs_nonneg _)
      (mul_nonneg (by norm_num) ((abs_nonneg _).trans ha))
  · refine ae_of_all _ fun x s hs => ?_
    simpa using (h.derivative s (hd hs) x).pow 2

end Path

end PeriodicFlow

end JabinWang
