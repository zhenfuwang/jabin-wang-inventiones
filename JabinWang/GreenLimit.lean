import JabinWang.GreenConcentration
import JabinWang.SmoothConvolution

/-!
# Recovery of periodic test values from normalized charges
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Metric Concentration

theorem kernel_limit (hm : 1 < m) (hu : PeriodicTest u) :
    Tendsto (fun n => ∫ y, kernel n y * u y ∂torusVolume m) atTop (𝓝 (u (-offset m))) := by
  obtain ⟨B,hB⟩ := hu.bounded
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨D,hD⟩ := kernel_error hm hu.1.continuous.continuousAt hB (half_pos hε)
  have ht : Tendsto (fun n => ε/2 + scale n * D) atTop (𝓝 (ε/2)) := by
    simpa only [zero_mul,add_zero] using (scale_limit.mul_const D).const_add (ε/2)
  filter_upwards [ht.eventually (gt_mem_nhds (half_lt_self hε))] with n hn
  have hk := (kernel_test m n).integrable
  have hh := norm_integral_le_of_norm_le
    ((hk.mul_const (ε/2)).add (integrable_const (scale n * D))) (hD n)
  simp only [mul_sub] at hh
  rw [integral_sub (hu.integrable_mul_right hk) (hk.mul_const _),
    integral_mul_const,kernel_mass hm,one_mul,integral_add' (hk.mul_const _) (integrable_const _),
    integral_mul_const,kernel_mass hm,one_mul,integral_const,measureReal_univ_eq_one,one_smul] at hh
  rw [dist_eq_norm]
  exact hh.trans_lt hn

def blur (n : ℕ) (u : Cell m → ℝ) (x : Cell m) :=
  ∫ y, kernel n y * u (x - offset m - y) ∂torusVolume m

theorem blur_tendsto (hm : 1 < m) (hu : PeriodicTest u) (x : Cell m) :
    Tendsto (fun n => blur n u x) atTop (𝓝 (u x)) := by
  simpa only [blur,sub_neg_eq_add,sub_add_cancel] using
    kernel_limit hm (hu.reflect (x - offset m))

theorem blur_bound (hm : 1 < m) (hb : ∀ y, ‖u y‖ ≤ B) (n : ℕ) (x : Cell m) :
    ‖blur n u x‖ ≤ B := by
  refine (norm_integral_le_of_norm_le ((kernel_test m n).integrable.mul_const B)
    (ae_of_all _ fun y => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_of_nonneg (kernel_nonneg hm n y)]
    exact mul_le_mul_of_nonneg_left (hb _) (kernel_nonneg hm n _)
  rw [integral_mul_const,kernel_mass hm,one_mul]

theorem blur_measurable (hu : PeriodicTest u) (n : ℕ) : Measurable (blur n u) := by
  have h : Continuous (fun z : Cell m × Cell m => kernel n z.2 * u (z.1 - offset m - z.2)) :=
    ((kernel_test _ _).1.continuous.comp continuous_snd).mul (hu.1.continuous.comp
      ((continuous_fst.sub continuous_const).sub continuous_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem blur_integral (hm : 1 < m) (hu : PeriodicTest u) (μ : Measure (Cell m))
    [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x, blur n u x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  obtain ⟨B,hB⟩ := hu.bounded
  exact tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (blur_measurable hu n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (blur_bound hm hB n))
    (ae_of_all _ (blur_tendsto hm hu))

end Shear.Green

end

end JabinWang
