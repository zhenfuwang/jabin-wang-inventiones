import Checks.TwoModesSolution
import JabinWang.Pearson
import JabinWang.SingularObservation

/-!
# Quadratic initial entropy cost of the second harmonic
-/

namespace JabinWang.Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

theorem positive (ha : 0 ≤ a) (hb : a ≤ 1) (hs : 0 ≤ s) (x : Cell 2) :
    0 < profile a s x :=
  (by norm_num : (0:ℝ) < 1/2).trans_le ((smooth ha hb s).lower s (right_mem_Icc.mpr hs) x)

theorem pearson (a : ℝ) (x : Cell 2) :
    (profile a 0 x - reference 0 x)^2 / reference 0 x ≤ a^2 := by
  rw [div_le_iff₀ (show 0 < reference 0 x from positive le_rfl zero_le_one le_rfl x)]
  have hl : 1/2 ≤ reference 0 x := (smooth le_rfl zero_le_one 0).lower 0 (by simp) x
  have he : profile a 0 x - reference 0 x = a * (1/32) * wave 1 x := by
    rw [profile_eq, reference_eq]
    norm_num [weight, gain]
  rw [he, mul_pow, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  have hx : wave 1 x ^ 2 ≤ 1 := by
    simpa using sq_le_sq.mpr ((abs_cos_le_one (x 1 * frequency 1)).trans (le_abs_self _))
  linarith

theorem initial (hT : 0 ≤ T) (hN : 0 < N) (ha : 0 ≤ a) (hb : a ≤ 1) :
    particleKL (torusVolume 2) (particles a T N 0) (reference 0) ≤ ENNReal.ofReal (a^2) := by
  rw [particles_eq a N (left_mem_Icc.mpr hT)]
  have hp := smooth ha hb 0
  have hq := smooth le_rfl zero_le_one 0
  have hc : Continuous (reference 0) := (hq.slice 0).1.continuous
  have hr : ∀ x, 0 < reference 0 x := positive le_rfl zero_le_one le_rfl
  have hi := SingularFlow.cell_integrable ((((hp.slice 0).1.continuous.sub hc).pow 2).div hc
    (fun x => (hr x).ne'))
  refine (particleKL_tensor_le_pearson hN
    (ae_of_all _ fun x => (positive ha hb le_rfl x).le) (ae_of_all _ hr)
    (hp.mass 0 (by simp)) (hq.mass 0 (by simp)) hi).trans (ENNReal.ofReal_le_ofReal ?_)
  simpa using integral_mono hi (integrable_const _) (pearson a)

theorem initial_rate (hT : 0 ≤ T) (hN : 0 < N) :
    particleKL (torusVolume 2) (particles (size N) T N 0) (reference 0) ≤
      ENNReal.ofReal (1 / N) :=
  (initial hT hN (size_pos hN).le (size_le hN)).trans_eq (congrArg ENNReal.ofReal (size_sq N))

end JabinWang.Checks.TwoModes
