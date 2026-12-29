import JabinWang.JFA.UniformTaylor
import JabinWang.JFA.JumpMoments
import JabinWang.JFA.SliceProjection

/-!
# The signed velocity differences converge to the weak derivative
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ContDiff Topology

variable {J Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Fintype J] [DecidableEq J] {φ : Y → ℝ} {τ : ℝ}

theorem signed_error (hd : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hτ : 0 < τ) (D : ℝ) (a : J → Y) (j : J) :
    ∃ C : ℝ, ∀ h, 0 < h → ∀ x u : Y,
      (∀ σ, ‖jump a u h (amplitude τ h) σ‖ ≤ D * Real.sqrt h) →
      |fderiv ℝ φ x (a j) - (𝔼 σ, coin σ j * φ (x+jump a u h (amplitude τ h) σ)) /
        amplitude τ h| ≤ C * Real.sqrt h := by
  obtain ⟨L,hL,h⟩ := test_linear hd hs
  refine ⟨L * D^2 / Real.sqrt (2*τ),fun t ht x u hb => ?_⟩
  let z := jump a u t (amplitude τ t)
  let f := fun σ => φ (x+z σ) - φ x - fderiv ℝ φ x (z σ)
  have ha : |𝔼 σ, coin σ j * f σ| ≤ L * D^2 * t := by
    refine avg_error fun σ => ?_
    rw [abs_mul,abs_coin,one_mul,← Real.norm_eq_abs]
    refine (h x (z σ)).trans ?_
    calc
      _ ≤ L * (D * Real.sqrt t)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hb σ) _) hL
      _ = _ := by rw [mul_pow,Real.sq_sqrt ht.le,mul_assoc]
  simp only [f,z,mul_sub,Finset.expect_sub_distrib,← Finset.expect_mul,mean_coin,
    zero_mul,sub_zero,jump_signed] at ha
  rw [← mul_div_cancel_right₀ (fderiv ℝ φ x (a j)) (amplitude_pos hτ ht).ne',
    ← sub_div,abs_div,abs_of_pos (amplitude_pos hτ ht),abs_sub_comm,div_le_iff₀ (amplitude_pos hτ ht),
    mul_comm (fderiv ℝ φ x (a j))]
  refine ha.trans_eq ?_
  rw [amplitude_scale hτ.le]
  have hq : 0 < Real.sqrt (2*τ) := by positivity
  field_simp
  rw [Real.sq_sqrt ht.le]

section Integration
variable {E : Type*} [MeasurableSpace E] {m : Measure E} {p f g : E → ℝ} {C : ℝ}

theorem weighted_top (hp : Density m p) (hf : Measurable f) (h : ∀ x, |f x| ≤ C) :
    Integrable (fun x => p x * f x) m := hp.integrable.mul_of_top_left (top_of_abs hf h)

theorem weighted_abs (hp : Density m p) (h : ∀ᵐ x ∂m, |f x| ≤ C) :
    |∫ x, p x * f x ∂m| ≤ C := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hp.integrable.mul_const C) ?_).trans ?_
  · filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp.nonneg x)]
    exact mul_le_mul_of_nonneg_left hx (hp.nonneg x)
  · rw [integral_mul_const,hp.mass,one_mul]

theorem weighted_sub (hp : Density m p) (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun x => p x * g x) m) (h : ∀ᵐ x ∂m, |f x - g x| ≤ C) :
    |(∫ x, p x * f x ∂m) - ∫ x, p x * g x ∂m| ≤ C := by
  have hm := hf.sub hg
  have hl := weighted_abs (f := fun x => f x - g x) hp h
  have hu : Integrable (fun x => p x * (f x - g x)) m := hp.integrable.mul_of_top_left
    (memLp_top_of_bound hm.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using h))
  have hs : Integrable (fun x => p x * f x) m := by
    exact (hu.add hi).congr (ae_of_all _ fun x => by rw [Pi.add_apply,mul_sub,sub_add_cancel])
  simp only [mul_sub, integral_sub hs hi] at hl
  exact hl

end Integration


end
end JabinWang.JFA.Split
