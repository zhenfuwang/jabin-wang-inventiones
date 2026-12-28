import JabinWang.ShearGain
import JabinWang.ShearTrace

/-!
# Uniform control of the heat test by the drift moment
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

variable {κ : KernelDistribution (m+1)} {η : ℝ → ℝ} {u : Cell m → ℝ}
  {ρ : ℝ → State N m → ℝ}

variable {p : State N m → ℝ} {w : Fin N → Slab N m → E}
theorem charge_le (hδ : 0 < δ) (hs : 0 ≤ s) (y : Cell m) :
    charge δ s y ≤ 2 * (s + 1) * barrier δ (s + 1) y := by
  unfold charge
  rw [mul_assoc,mul_comm δ,← barrier_succ hδ s y]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (square_nonneg _))
      (barrier_pos hδ _ _).le) (by positivity)

theorem barrier_weaker (hδ : 0 < δ) (hs : 0 ≤ s) {y : Cell m}
    (hy : y ∈ testCell m) (hp : 0 < radius y) :
    barrier δ s y ≤ power (2 * (s + 1)) y :=
  (barrier_le hδ.le hs hy hp).trans (power_mono hp (by linarith))

theorem source_bound (hδ : 0 < δ) (hs : 0 ≤ s) (hd : 2 * (s + 1) ≤ m)
    {y : Cell m} (hy : y ∈ testCell m) (hp : 0 < radius y) :
    |source δ s y| ≤ (m + s + 1) * power (2 * (s + 1)) y := by
  have h₀ := barrier_weaker hδ hs hy hp
  have h₁ := barrier_le hδ.le (show 0 ≤ s + 1 by positivity) hy hp
  have hw := power_nonneg (2 * (s + 1)) y
  refine abs_le.mpr ⟨?_,?_⟩
  · have hv := mul_nonneg (sub_nonneg.mpr hd) (barrier_pos hδ (s+1) y).le
    have he := mul_nonneg (show 0 ≤ (m:ℝ) + s by positivity) hw
    linarith [source_lower hδ hs y,charge_nonneg hδ hs y]
  have hm := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) m)
  have he := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ s + 1 by positivity)
  linarith [source_upper hδ hs y,charge_le hδ hs y]

theorem lap_barrier_bound (hδ : 0 < δ) (hs : 0 ≤ s) (hd : 2 * (s + 1) ≤ m)
    {y : Cell m} (hy : y ∈ testCell m) (hp : 0 < radius y) :
    ‖lap (barrier δ s) y‖ ≤ k ^ 2 * s * (m + s + 1) * power (2 * (s + 1)) y := by
  rw [← norm_neg,lap_source hδ,norm_mul,Real.norm_of_nonneg
    (show 0 ≤ k ^ 2 * s by positivity),Real.norm_eq_abs,mul_assoc (k ^ 2 * s)]
  exact mul_le_mul_of_nonneg_left (source_bound hδ hs hd hy hp) (by positivity)

theorem heat_barrier_bound (hs : 0 ≤ s) (hd : 2 * (s + 1) ≤ m)
    (σ T : ℝ) (hη : ContDiff ℝ ∞ η) :
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ y ∈ testCell m, 0 < radius y →
      ∀ t ∈ Icc 0 T, ‖heat σ (barrier δ s) η t y‖ ≤ C * power (2 * (s + 1)) y := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hη.continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (hη.continuous_deriv (by simp)).continuousOn
  let L := k ^ 2 * s * (m + s + 1)
  refine ⟨D + ‖σ‖ * (L * B),fun δ hδ y hy hp t ht => ?_⟩
  have h₁ : ‖barrier δ s y * deriv η t‖ ≤ power (2 * (s + 1)) y * D := by
    rw [norm_mul,Real.norm_of_nonneg (barrier_pos hδ _ _).le]
    exact mul_le_mul (barrier_weaker hδ hs hy hp) (hD t ht)
      (norm_nonneg _) (power_nonneg _ _)
  have h₂ : ‖σ * (lap (barrier δ s) y * η t)‖ ≤
      ‖σ‖ * (L * power (2 * (s + 1)) y * B) := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (lap_barrier_bound hδ hs hd hy hp)
      (hB t ht) (norm_nonneg _) (mul_nonneg (by positivity) (power_nonneg _ _))) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

end

end Shear

end JabinWang
