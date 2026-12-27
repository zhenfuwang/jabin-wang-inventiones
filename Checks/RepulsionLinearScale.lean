import Checks.RepulsionMarginal
import Checks.RepulsionFourth
import JabinWang.RepulsiveMarginals

/-!
# The finite-time scale of the marginal errors
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

variable {p : (Fin N → Cell d) → ℝ} {k : ℕ} {j : Fin d} {e : Fin d → E}

variable (he : Orthonormal ℝ e) (hσ : 0 < σ)
    (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 (interaction j) σ σ T)

variable (hT : 0 < T)

/-- The first marginal remains exactly uniform. Each further
observation contributes at the scale min(s,1)/N. -/
noncomputable def scale (N k : ℕ) (s : ℝ) := min s 1 * (((k:ℝ)-1) / N)

noncomputable def linearUpper (T : ℝ) :=
  2 * PeriodicFlow.envelope rate (rate^2*(4-1)) T

noncomputable def linearLower (σ T : ℝ) :=
  16 * lowerRate σ / (linearUpper T * momentBound)

theorem scale_nonneg (N : ℕ) (hk : 0 < k) (hs : 0 ≤ s) : 0 ≤ scale N k s :=
  mul_nonneg (le_min hs zero_le_one) (div_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hk)) (Nat.cast_nonneg _))

theorem scale_mono (N : ℕ) (hk : 0 < k) (hs : s ≤ T) : scale N k s ≤ scale N k T :=
  mul_le_mul_of_nonneg_right (min_le_min hs le_rfl)
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (Nat.cast_nonneg _))

theorem linearUpper_pos (T : ℝ) : 0 < linearUpper T :=
  mul_pos (by norm_num) (PeriodicFlow.envelope_pos _ _ _)

theorem linearLower_pos (hσ : 0 < σ) (T : ℝ) : 0 < linearLower σ T :=
  div_pos (mul_pos (by norm_num) (lowerRate_pos hσ)) (mul_pos (linearUpper_pos _) momentBound_pos)

include he hσ hp hT

theorem marginal_square_upper (hN : 1 < N) (hs : s ∈ Icc 0 T) (hk : 0 < k)
    (b : Fin k ↪ Fin N) :
    let m := marginalDensity (torusVolume d) b (ρ s)
    MemLp m 2 (base k d) ∧ (∫ x, (m x - 1)^2 ∂base k d) ≤ (linearUpper T * scale N k s)^2 := by
  intro m
  obtain ⟨_,h⟩ := mode hN j
  obtain ⟨hi,hb,_⟩ := h.marginal_rates hT hσ he hp hs hN b
  refine ⟨hi,?_⟩
  rcases (show 1 ≤ k from hk).eq_or_lt with ha|ha
  · subst k
    have heq := h.uniform_singleton hT hσ he hp hs b
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans_le ?_
    · filter_upwards [heq] with x hx
      simp [m,hx]
    rw [integral_zero]
    exact sq_nonneg _
  refine hb.trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (PeriodicFlow.envelope_pos _ _ _).le
    (le_min hs.1 zero_le_one)) (by positivity)) ?_ 2)
  have ht : (2:ℝ) ≤ k := by exact_mod_cast ha
  have hv : (k:ℝ)/N ≤ 2 * (((k:ℝ)-1)/N) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [ht]) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (PeriodicFlow.envelope_pos _ _ _).le (le_min hs.1 zero_le_one))).trans_eq ?_
  unfold linearUpper scale
  ring

end Checks.Repulsion

end JabinWang
