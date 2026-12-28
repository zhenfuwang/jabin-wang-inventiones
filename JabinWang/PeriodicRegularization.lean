import JabinWang.PeriodicPath
import JabinWang.PeriodicFlux
import JabinWang.PeriodicInteriorTrace

/-!
# Bounds at a fixed smoothing scale
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

theorem generator_bound (hb : ∀ a, JointPeriodicTest (b a)) (σ : ℝ)
    (hf : JointPeriodicTest φ) :
    ∃ C, ∀ x y, |generator b σ (fun z => φ (x-z)) y| ≤ C := by
  obtain ⟨L,hL⟩ := (lap_test hf).2.2
  choose B hB using fun a => (hb a).2.2
  choose D hD using fun a => (grad_test hf a).2.2
  refine ⟨|σ| * L + ∑ a, B a * D a, fun x y => ?_⟩
  simp only [generator,lap_reflect hf,transport,grad_reflect hf]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg _)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul, abs_neg]
  exact mul_le_mul (hB a _) (hD a _) (abs_nonneg _) ((abs_nonneg _).trans (hB a y))

noncomputable def smoothed (φ : Config N d → ℝ) (ρ : ℝ → Config N d → ℝ) (t : ℝ) :=
  convolve φ (ρ t)

noncomputable def speed (φ : Config N d → ℝ) (ρ : ℝ → Config N d → ℝ)
    (b : Axis N d → Config N d → ℝ) (σ t : ℝ) :=
  forward σ (smoothed φ ρ t) (current φ (ρ t) b)

/-- Only translates of one reflected test are needed. This permits
averaging out coordinates carrying an additional singular drift. -/
theorem path_of_local (hb : ∀ a, JointPeriodicTest (b a))
    (hp : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ ρ s x)
    (hm : ∀ s ∈ Icc 0 T, (∫ x, ρ s x ∂base N d) = 1)
    (hc : LocalTrace ρ T) (hf : JointPeriodicTest φ)
    (he : ∀ x, BalanceOn ρ b σ T (fun y => φ (x-y))) :
    Path (smoothed φ ρ) (speed φ ρ b σ) T := by
  have hi {s} (hs : s ∈ Icc 0 T) := integrable_of_integral_eq_one (hm s hs)
  have hd (t) (ht : t ∈ Ioo 0 T) (x) :
      HasDerivAt (fun s => smoothed φ ρ s x) (speed φ ρ b σ t x) t := by
    unfold speed smoothed
    rw [← generator_convolve hf (hi (Ioo_subset_Icc_self ht)) hb]
    obtain ⟨s,hts,hs⟩ := exists_between ht.2
    have hu : BalanceOn ρ b σ s (fun y => φ (x-y)) :=
      fun r hr => he x r (Icc_subset_Icc_right hs.le hr)
    exact hu.derivative (hc.prefix hs) hb (hf.reflect x) ⟨ht.1,hts⟩
  have hx (x : Config N d) : ContinuousOn (fun s => smoothed φ ρ s x) (Icc 0 T) := by
    intro t ht
    have hT := ht.1.trans ht.2
    exact (he x).continuous hT (hc.integrable hp hm (right_mem_Icc.mpr hT)
      (generator_test hb σ (hf.reflect x))) t ht
  have hu (s) (hs : s ∈ Icc 0 T) := convolve_test hf (hi hs)
  refine ⟨hu,fun s hs => forward_test _ (hu _ hs) (current_test hf (hi hs) hb),
    hx,hd,?_⟩
  obtain ⟨A,hA⟩ := hf.2.2
  obtain ⟨C,hC⟩ := generator_bound hb σ hf
  refine ⟨max A C,fun s hs x => ⟨(convolve_bound (hp s hs) (hm s hs) hA x).trans
    (le_max_left _ _),?_⟩⟩
  unfold speed smoothed
  rw [← generator_convolve hf (hi hs) hb, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi hs).mul_const C)
    (ae_of_all _ fun y => ?_)).trans ?_
  · rw [norm_mul,Real.norm_of_nonneg (hp s hs y),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC x y) (hp s hs y)
  rw [integral_mul_const,hm s hs,one_mul]
  exact le_max_right _ _

theorem path_of_balance (hb : ∀ a, JointPeriodicTest (b a))
    (hp : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ ρ s x)
    (hm : ∀ s ∈ Icc 0 T, (∫ x, ρ s x ∂base N d) = 1)
    (hc : JointTraceContinuous ρ T) (hf : JointPeriodicTest φ)
    (he : ∀ x, BalanceOn ρ b σ T (fun y => φ (x-y))) :
    Path (smoothed φ ρ) (speed φ ρ b σ) T :=
  path_of_local hb hp hm (local_of_joint hc) hf he

/-- The regularized law and its flux solve the spatially smooth equation
on the interior of the full time interval. -/
theorem Equation.path (h : Equation ρ b σ T) (hf : JointPeriodicTest φ) :
    Path (smoothed φ ρ) (speed φ ρ b σ) T := by
  exact path_of_balance h.smooth h.nonneg h.mass h.trace hf (fun x => h.balance _ (hf.reflect x))

end PeriodicFlow

end JabinWang
