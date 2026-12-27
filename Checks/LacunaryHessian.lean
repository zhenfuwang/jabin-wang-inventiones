import Checks.LacunaryDensity

/-!
# Failure of every uniform second-order Sobolev bound
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


theorem test_bound {r : Cell 2 → ℝ} {p : ℝ≥0∞} {M : ℝ} (hp : 1 ≤ p)
    (hr : TorusSobolevAt r p M) (n : ℕ) :
    |(frequency n) ^ 2 * ∫ x, r x * wave n x ∂torusVolume 2| ≤ M := by
  obtain ⟨_, g, H, hg, hh⟩ := hr
  have hx := hh (finProdFinEquiv (1,1))
  simp only [Equiv.symm_apply_apply] at hx
  obtain ⟨hH, hw⟩ := hx
  have hi := hH.mem.integrable hp
  have he := ENNReal.toReal_mono hH.mem.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hp hH.mem.aestronglyMeasurable)
  rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable] at he
  have ha := hw _ (test n)
  rw [(hg 1).2 _ ((test n).partial 1), neg_neg, harmonic] at ha
  simp only [mul_left_comm (r _) (-_ : ℝ), integral_const_mul] at ha
  rw [neg_mul] at ha
  rw [← abs_neg, ← ha, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((test n).integrable_mul_right hi).norm hi.norm (fun x => ?_)).trans (he.trans hH.bound))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

theorem at_zero (n : ℕ) (σ : ℝ) :
    frequency n ^ 2 * (amplitude σ 0 n / 2) = π ^ 2 / 2 * 2 ^ n := by
  simp only [amplitude, max_self, mul_zero, exp_zero, mul_one, frequency, gain]
  rw [mul_pow, ← pow_mul, mul_comm n, pow_mul]
  calc
    _ = π^2 / 2 * (((4:ℝ)^2)^n * (1/8)^n) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

/-- The obstruction is unchanged by choosing different representatives.
The coefficient against each fixed mode is continuous at time zero.
A uniform Hessian bound at almost every positive time would therefore
bound all initial coefficients by the same number. -/
theorem no_uniform_bound (hσ : 0 ≤ σ) (hT : 0 < T) {r : ℝ → Cell 2 → ℝ}
    (he : ∀ᵐ t ∂volume.restrict (Icc 0 T), r t =ᵐ[torusVolume 2] density σ t)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (M : ℝ) :
    ¬ ∀ᵐ t ∂volume.restrict (Icc 0 T), TorusSobolevAt (r t) p M := by
  intro h
  have hb (n : ℕ) : π ^ 2 / 2 * 2 ^ n ≤ M := by
    let A := fun t => frequency n ^ 2 * (amplitude σ t n / 2)
    have ha : Continuous A := by unfold A amplitude; fun_prop
    have hm : (fun t => min (A t) M) =ᵐ[volume.restrict (Icc 0 T)] A := by
      filter_upwards [h,he] with t ht hu
      have hi := test_bound hp ht n
      have hx : (∫ x, r t x * wave n x ∂torusVolume 2) =
          ∫ x, density σ t x * wave n x ∂torusVolume 2 :=
        integral_congr_ae (hu.mul (ae_eq_refl (wave n)))
      rw [hx, moment hσ t n] at hi
      exact min_eq_left ((le_abs_self _).trans hi)
    have hz := Measure.eqOn_Icc_of_ae_eq volume hT.ne hm (ha.min continuous_const).continuousOn
      ha.continuousOn (left_mem_Icc.mpr hT.le)
    rw [← at_zero n σ]
    exact min_eq_left_iff.mp hz
  have hp' : 0 < π ^ 2 / 2 := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / (π ^ 2 / 2)) (by norm_num : (1:ℝ) < 2)
  exact ((div_lt_iff₀' hp').mp hn).not_ge (hb n)

theorem not_torus (hσ : 0 ≤ σ) (hT : 0 < T) {S : Set ℝ} {p c : ℝ}
    (hp : 1 ≤ p) (hs : p ∈ S) : ¬ TorusReference (density σ) T c S := by
  intro h
  obtain ⟨M, _, hm⟩ := h.spatial p hs
  exact no_uniform_bound hσ hT (ae_of_all _ fun _ => ae_eq_refl _)
    (ENNReal.one_le_ofReal.mpr hp) M hm

end Checks.Lacunary

end JabinWang
