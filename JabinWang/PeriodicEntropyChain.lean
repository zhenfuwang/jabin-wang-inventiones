import JabinWang.PeriodicEntropySlope

/-!
# Entropy chain rule at fixed spatial resolution
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {u v : ℝ → Config N d → ℝ} {δ : ℝ}

namespace Path

private theorem chain {g : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt g a t) (hp : 0 < g t) :
    HasDerivAt (fun s => entropy (g s)) (Real.log (g t) * a) t := by
  have he := (((hd.mul (hd.log hp.ne')).sub hd).add_const 1)
  convert he using 1
  field_simp
  ring

variable (h : Path u v T) (hp : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ u s x) (hδ : 0 < δ)
include h hp hδ

theorem bounds :
    ∃ C, ∀ s ∈ Icc 0 T, ∀ x, ‖entropy (u s x + δ)‖ ≤ C ∧
      ‖Real.log (u s x + δ) * v s x‖ ≤ C := by
  obtain ⟨D,hD⟩ := h.bound
  have hl : ContinuousOn Real.log (Icc δ (D+δ)) :=
    Real.continuousOn_log.mono (fun _ hx => (hδ.trans_le hx.1).ne')
  have he : ContinuousOn entropy (Icc δ (D+δ)) :=
    ((continuousOn_id.mul hl).sub continuousOn_id).add continuousOn_const
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hl
  refine ⟨max A (B*D), fun s hs x => ?_⟩
  have hu := hD s hs x
  have hm : u s x + δ ∈ Icc δ (D+δ) :=
    ⟨le_add_of_nonneg_left (hp s hs x), add_le_add_right ((le_abs_self _).trans hu.1) δ⟩
  refine ⟨(hA _ hm).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  rw [norm_mul]
  exact mul_le_mul (hB _ hm) hu.2 (norm_nonneg _) ((norm_nonneg _).trans (hB _ hm))

theorem entropy_continuous :
    ContinuousOn (fun s => entropyIntegral (fun x => u s x + δ)) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := h.bounds hp hδ
  intro s hs
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (entropy_test ((h.spatial t ht).add (JointPeriodicTest.const δ))
      (fun y => add_pos_of_nonneg_of_pos (hp t ht y) hδ)).integral.1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ fun x => (hC t ht x).1
  have hu := (h.continuous x s hs).tendsto.add_const δ
  have hx := add_pos_of_nonneg_of_pos (hp s hs x) hδ
  exact ((hu.mul (hu.log hx.ne')).sub hu).add_const 1

theorem entropy_derivative (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => entropyIntegral (fun x => u s x + δ))
      (entropySlope δ (u t) (v t)) t := by
  obtain ⟨C,hC⟩ := h.bounds hp hδ
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds ht)
  have hh := Ioo_subset_Icc_self ht
  have hf (s) (hs : s ∈ Icc 0 T) := (h.spatial s hs).add (JointPeriodicTest.const δ)
  have ha (s) (hs : s ∈ Icc 0 T) (x) := add_pos_of_nonneg_of_pos (hp s hs x) hδ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := base N d)
    (F := fun s x => entropy (u s x + δ)) (F' := fun s x => Real.log (u s x + δ) * v s x)
    hr ?_ (entropy_test (hf t hh) (ha t hh)).integral
    (((log_test (hf t hh) (ha t hh)).mul (h.speed t hh)).integral.1)
    (ae_of_all _ fun x s hs => (hC s (Ioo_subset_Icc_self (hd hs)) x).2)
    (integrable_const C) ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using
      (entropy_test (hf s hs) (ha s hs)).integral.1
  · exact ae_of_all _ fun x s hs => chain ((h.derivative s (hd hs) x).add_const δ)
      (ha s (Ioo_subset_Icc_self (hd hs)) x)

/-- Integrability of the entropy derivative requires no continuity
assumption on the velocity of the path at the endpoints. -/
theorem entropy_balance (ht : 0 ≤ T) :
    IntervalIntegrable (fun s => entropySlope δ (u s) (v s)) volume 0 T ∧
    (∫ s in (0:ℝ)..T, entropySlope δ (u s) (v s)) =
      entropyIntegral (fun x => u T x + δ) - entropyIntegral (fun x => u 0 x + δ) := by
  have hi : IntervalIntegrable (fun s => entropySlope δ (u s) (v s)) volume 0 T := by
    obtain ⟨C,hC⟩ := h.bounds hp hδ
    let H := fun s => entropyIntegral (fun x => u s x + δ)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,IntegrableOn,
      ← restrict_Ioo_eq_restrict_Ioc]
    have he : deriv H =ᵐ[volume.restrict (Ioo 0 T)] fun s => entropySlope δ (u s) (v s) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => (h.entropy_derivative hp hδ hs).deriv
    refine Integrable.of_bound ((measurable_deriv H).aestronglyMeasurable.congr he) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    unfold entropySlope
    refine (norm_integral_le_of_norm_le (integrable_const C)
      (ae_of_all _ fun x => (hC s (Ioo_subset_Icc_self hs) x).2)).trans ?_
    simp
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (h.entropy_continuous hp hδ) (fun _ => h.entropy_derivative hp hδ) hi⟩

end Path

end PeriodicFlow

end JabinWang
