import JabinWang.PeriodicCoordinateEntropy
import JabinWang.PeriodicDirection

/-!
# Weak derivatives in the uniformly distributed directions
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d} {u v : Config N m → ℝ}
  {ε : ℝ} {i : Fin N} {j : Fin d}

theorem zero_on_bounded_projection (hi : Integrable φ (base N d))
    (hn : ∀ v : Config N m → ℝ, JointPeriodicTest v →
      (∫ x, φ x * v (project c x) ∂base N d) = 0)
    (hu : BoundedObservable u) :
    (∫ x, φ x * u (project c x) ∂base N d) = 0 := by
  obtain ⟨g,hg,⟨C,hC⟩,ha⟩ := exists_jointPeriodicTest_seq hu.measurable hu.bounded
  have hl : Tendsto (fun n => ∫ x, φ x * g n (project c x) ∂base N d) atTop
      (𝓝 (∫ x, φ x * u (project c x) ∂base N d)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ * C)
      (fun n => ((project_test c (hg n)).weighted hi).1) (hi.norm.mul_const _) (fun n => ?_)
      (((project_measure c).quasiMeasurePreserving.ae ha).mono fun _ hx => hx.const_mul _)
    exact ae_of_all _ fun x => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hC n _)) (norm_nonneg _))
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (hn _ (hg n)).symm))

theorem UniformComplement.pair_zero_of_integrable (h : UniformComplement c p)
    (hf : Integrable φ (base N d)) (hw : Integrable (fun x => p x * φ x) (base N d))
    (hn : ∀ ψ, JointPeriodicTest ψ → Retained c ψ →
      (∫ x, φ x * ψ x ∂base N d) = 0) :
    (∫ x, p x * φ x ∂base N d) = 0 := by
  obtain ⟨u,hm,hp,hi,he⟩ := h
  let g := fun (n : ℕ) (y : Config N m) => min (u y) (n:ℝ)
  have hu (n) : BoundedObservable (g n) := by
    refine ⟨hm.min measurable_const,n,fun y => ?_⟩
    rw [abs_of_nonneg (show 0 ≤ g n y from le_min (hp _) (by positivity))]
    exact min_le_right _ _
  have hz (n) := zero_on_bounded_projection (c := c) hf
    (fun _ hv => hn _ (project_test c hv) (project_retained c _)) (hu n)
  have hv : Integrable (fun x => u (project c x) * φ x) (base N d) :=
    hw.congr (he.mul (ae_eq_refl φ))
  have hl : Tendsto (fun n => ∫ x, φ x * g n (project c x) ∂base N d) atTop
      (𝓝 (∫ x, p x * φ x ∂base N d)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u (project c x) * φ x‖)
      (fun n => hf.aestronglyMeasurable.mul
        ((hu n).measurable.comp (project_measure c).measurable).aestronglyMeasurable)
      hv.norm (fun n => ae_of_all _ fun x => ?_) ?_
    · dsimp only
      rw [mul_comm,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (by
        rw [Real.norm_of_nonneg (show 0 ≤ g n _ from le_min (hp _) (by positivity)),
          Real.norm_of_nonneg (hp _)]
        exact min_le_left _ _) (norm_nonneg _)
    · filter_upwards [he] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (u (project c x)))]
        with n hn'
      rw [hx,mul_comm]
      exact congrArg (φ x * ·) (min_eq_left hn').symm
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hz n).symm))

theorem UniformComplement.integrable (h : UniformComplement c p) : Integrable p (base N d) := by
  obtain ⟨u,_,_,hm,he⟩ := h
  exact ((project_measure c).integrable_comp_of_integrable
    (integrable_of_integral_eq_one hm)).congr he.symm

theorem UniformComplement.pair_zero (h : UniformComplement c p) (hf : JointPeriodicTest φ)
    (hn : ∀ ψ, JointPeriodicTest ψ → Retained c ψ →
      (∫ x, φ x * ψ x ∂base N d) = 0) :
    (∫ x, p x * φ x ∂base N d) = 0 :=
  h.pair_zero_of_integrable hf.integral (hf.weighted h.integrable) hn

theorem UniformComplement.flat (h : UniformComplement c p) (hj : j ∉ range c) (i : Fin N) :
    FlatDirection p i j := by
  intro φ hf
  apply h.pair_zero (grad_test hf (i,j))
  intro ψ hg hr
  have hz := by_parts hg hf (i,j)
  simp only [grad,hr.zero hg hj,zero_mul,integral_zero,neg_zero] at hz
  simpa only [mul_comm] using hz

theorem UniformComplement.invariant (h : UniformComplement c p) (hf : JointPeriodicTest φ)
    {z : Config N d} (hz : project c z = 0) :
    (∫ x, p x * φ (x + z) ∂base N d) = ∫ x, p x * φ x ∂base N d := by
  have hi := h.integrable
  rw [← sub_eq_zero,← integral_sub ((hf.shift z).weighted hi) (hf.weighted hi)]
  simp_rw [← mul_sub]
  apply h.pair_zero ((hf.shift z).sub hf)
  intro ψ hg hr
  simp_rw [sub_mul]
  rw [integral_sub ((hf.shift z).mul hg).integral (hf.mul hg).integral,sub_eq_zero]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) ((hf.mul hg).integral_shift z)
  exact congrArg (φ (x+z) * ·) (hr x (x+z) (by
    change project c x = project c x + project c z
    rw [hz,add_zero]))

end PeriodicFlow

end JabinWang
