import JabinWang.SkewRegularVelocity
import JabinWang.UniformFormApproximation

/-!
# Testing the ordinary approximants against periodic functions
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

namespace Skew

namespace Potential

variable {d m : ℕ} {a : ℝ}

variable {A : Potential d} {B : ℕ → Potential d}
  {φ : Cell d → ℝ} {g : ℕ → Cell d → ℝ} {u : Cell d → ℝ}

theorem test_limit (hg : ∀ n, Integrable (g n) (torusVolume d))
    (hu : Integrable u (torusVolume d))
    (ht : Tendsto (fun n => ∫ x, |g n x - u x| ∂torusVolume d) atTop (𝓝 0))
    (hφ : PeriodicTest φ) :
    Tendsto (fun n => ∫ x, g n x * φ x ∂torusVolume d) atTop
      (𝓝 (∫ x, u x * φ x ∂torusVolume d)) := by
  obtain ⟨C,hC⟩ := hφ.bounded
  rw [tendsto_iff_dist_tendsto_zero]
  have hl := ht.mul_const C
  rw [zero_mul] at hl
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hl
  rw [Real.dist_eq,← integral_sub (hφ.integrable_mul_right (hg n)) (hφ.integrable_mul_right hu)]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_mul_const]
  refine integral_mono ((hφ.integrable_mul_right (hg n)).sub (hφ.integrable_mul_right hu)).abs
    (((hg n).sub hu).abs.mul_const _) (fun x => ?_)
  simp only [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

theorem Approximation.action (h : A.Approximation B) (j : Fin d) (hφ : PeriodicTest φ) :
    Tendsto (fun n => potentialKernel (B n).coeff j φ) atTop (𝓝 (potentialKernel A.coeff j φ)) := by
  have hi (M : Potential d) (k : Fin d) : Integrable (M.coeff j k) (torusVolume d) :=
    Integrable.of_bound (M.measurable j k).aestronglyMeasurable M.size
      (ae_of_all _ (M.bound j k))
  exact (tendsto_finset_sum _ fun k _ =>
    test_limit (fun n => hi (B n) k) (hi A k) (h.limit j k) (hφ.partial k)).neg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Cell d → E} {G : ℕ → Cell d → E} {e : Fin d → E} {f : Cell d → ℝ}

theorem velocity_limit (A : Potential d) (he : Orthonormal ℝ e) (j : Fin d)
    (hφ : PeriodicTest φ) :
    Tendsto (fun n => ∫ x, ⟪A.velocity e n x,e j⟫ * φ x ∂torusVolume d) atTop
      (𝓝 (potentialKernel A.coeff j φ)) :=
  (A.mollified_approximation.action j hφ).congr' (Eventually.of_forall fun n =>
    ((A.velocity_represents he n).parts j φ hφ).symm)

theorem field_limit (A : Potential d) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hg : UniformFormApproximation F f e G)
    (j : Fin d) (hφ : PeriodicTest φ) :
    Tendsto (fun n => ∫ x, ⟪(G n + A.velocity e n) x,e j⟫ * φ x ∂torusVolume d) atTop
      (𝓝 ((∫ x, ⟪F x,e j⟫ * φ x ∂torusVolume d) + potentialKernel A.coeff j φ)) := by
  obtain ⟨_,_,_,ht⟩ := hg.estimate j
  have hl := test_limit (fun n => (hg.divergence n).component_integrable j)
    (hF.component_integrable j) ht hφ
  refine (hl.add (A.velocity_limit he j hφ)).congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.add_apply,inner_add_left,add_mul]
  exact (integral_add (hφ.integrable_mul_right ((hg.divergence n).component_integrable j))
    (hφ.integrable_mul_right ((A.velocity_represents he n).integrable.inner_const (e j)))).symm

end Potential

end Skew

end

end JabinWang
