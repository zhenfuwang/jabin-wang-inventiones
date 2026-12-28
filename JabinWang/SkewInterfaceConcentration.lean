import JabinWang.SkewInterfaceTests
import JabinWang.SkewVelocityLimit

/-!
# Quantifying concentration in bounded approximations
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

namespace Skew

namespace Potential

variable {d m : ℕ} {a : ℝ}

variable {i j : Fin (m+1)} {K R : ℝ}
    {g : Cell (m+1) → ℝ} {u : ℕ → Cell (m+1) → ℝ}

/-- Testing only costs the excess above K and K times the L¹ norm of
the test. No pointwise sign condition on the velocity is needed. -/
theorem excess_bound (hg : Integrable g (torusVolume (m+1)))
    {φ : Cell (m+1) → ℝ} (hφ : PeriodicTest φ) (hb : ∀ x, |φ x| ≤ 1) (K : ℝ) :
    (∫ x, g x * φ x ∂torusVolume (m+1)) - K * (∫ x, |φ x| ∂torusVolume (m+1)) ≤
      ∫ x, max (|g x| - K) 0 ∂torusVolume (m+1) := by
  have hi := hφ.integrable.abs.const_mul K
  rw [← integral_const_mul, ← integral_sub (hφ.integrable_mul_right hg) hi]
  refine integral_mono ((hφ.integrable_mul_right hg).sub hi)
    ((hg.abs.sub (integrable_const K)).pos_part) (fun x => ?_)
  have ha := le_abs_self (g x * φ x)
  rw [abs_mul] at ha
  calc
    _ ≤ |g x| * |φ x| - K * |φ x| := sub_le_sub ha le_rfl
    _ = (|g x| - K) * |φ x| := (sub_mul _ _ _).symm
    _ ≤ max (|g x| - K) 0 * |φ x| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    _ ≤ _ := mul_le_of_le_one_right (le_max_right _ _) (hb x)

/-- Each of the two interfaces forces one unit of concentration, even
after adding an arbitrary integrable background. The threshold K is
fixed before taking the approximation limit. -/
theorem band_concentration (hij : i ≠ j) (ha : a ∈ Ioo (0:ℝ) 1)
    (hg : Integrable g (torusVolume (m+1))) (hu : ∀ n, Integrable (u n) (torusVolume (m+1)))
    (ht : ∀ φ, PeriodicTest φ → Tendsto (fun n => ∫ x, u n x * φ x ∂torusVolume (m+1))
      atTop (𝓝 ((∫ x, g x * φ x ∂torusVolume (m+1)) + potentialKernel (band i j a).coeff i φ)))
    (K : ℝ) (hR : R < 2) :
    ∀ᶠ n in atTop, R < ∫ x, max (|u n x| - K) 0 ∂torusVolume (m+1) := by
  have h₁ : Tendsto (fun l => ∫ x, g x * faceTest j a l x ∂torusVolume (m+1))
      atTop (𝓝 0) := by
    rw [← integral_zero (μ := torusVolume (m+1)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
      (fun l => (face_test j a l).integrable_mul_right hg |>.aestronglyMeasurable)
      hg.norm (fun l => ae_of_all _ fun x => ?_) ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (face_bound _ _ _ _)
    filter_upwards [face_vanish j ha] with x hx
    simpa using hx.const_mul (g x)
  have h₂ : Tendsto (fun l => ∫ x, |faceTest j a l x| ∂torusVolume (m+1))
      atTop (𝓝 0) := by
    rw [← integral_zero (μ := torusVolume (m+1)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun l => (face_test j a l).integrable.abs.aestronglyMeasurable)
      (integrable_const _) (fun l => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact face_bound _ _ _ _
    filter_upwards [face_vanish j ha] with x hx
    simpa using hx.abs
  have hl := (h₁.add (face_action hij ha)).sub (h₂.const_mul K)
  rw [zero_add,mul_zero,sub_zero] at hl
  obtain ⟨l,hl⟩ := (hl.eventually (lt_mem_nhds hR)).exists
  have hn := (ht _ (face_test j a l)).sub_const (K *
    (∫ x, |faceTest j a l x| ∂torusVolume (m+1)))
  filter_upwards [hn.eventually (lt_mem_nhds hl)] with n h
  exact h.trans_le (excess_bound (hu n) (face_test j a l) (face_bound j a l) K)

end Potential

end Skew

end

end JabinWang
