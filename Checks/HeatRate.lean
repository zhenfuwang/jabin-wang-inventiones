import Checks.HeatTensors
import Checks.BelowDiffusion

/-!
# Sharp order in N for a viscosity error of order N^(-1/2)

The diffusion approaches one from above or below. The initial entropy
is zero, but at every fixed positive time the normalized entropy is
bounded above and below by positive multiples of 1/N.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

variable {N : ℕ} {s t τ : ℝ}

noncomputable def aboveDiffusion (N : ℕ) : ℝ := 1 + Real.sqrt (1 / N) / 2

theorem aboveDiffusion_gt (hN : 0 < N) : 1 < aboveDiffusion N := by
  unfold aboveDiffusion
  exact lt_add_of_pos_right _ (by positivity)

theorem aboveDiffusion_square (N : ℕ) : (1 - aboveDiffusion N) ^ 2 = 1 / 4 / N := by
  rw [aboveDiffusion, sub_add_cancel_left, neg_sq, div_pow, Real.sq_sqrt (by positivity)]
  ring

theorem heatParticles_rate (hN : 0 < N) (ht : 0 < t) (hs : s ∈ Ioc 0 t)
    (hτ : τ = belowDiffusion N ∨ τ = aboveDiffusion N) :
    let H := fun q => particleKL (torusVolume 2) (heatParticles N τ t q) (heatProfile 1 q)
    let L := (2 : ℝ) * (FirstOrder.size (heatProfile 1) t / (1 / 2))
    let A := heatLower (3 / 2) s / 4
    let B := L ^ 2 * s / 4
    EntropySolution (heatParticles N τ t) shearBasis (shearField singularProfile) 0 0 τ t ∧
      H 0 = 0 ∧ 0 < A ∧ ENNReal.ofReal (A / N) ≤ H s ∧ H s ≤ ENNReal.ofReal (B / N) := by
  intro H L A B
  have hr := belowDiffusion_range hN
  have hd : (1 - τ) ^ 2 = 1 / 4 / N ∧ 1 / 2 ≤ τ ∧ τ ≤ 3 / 2 := by
    rcases hτ with rfl | rfl
    · exact ⟨belowDiffusion_square N, hr.1, by linarith [hr.2]⟩
    · refine ⟨aboveDiffusion_square N, by linarith [aboveDiffusion_gt hN], ?_⟩
      unfold aboveDiffusion
      unfold belowDiffusion at hr
      linarith [hr.1]
  have hp : 0 < τ := lt_of_lt_of_le (by norm_num) hd.2.1
  have ha := heatParticles_sandwich hN ht (Ioc_subset_Icc_self hs) zero_lt_one hp
    (by norm_num : (1 : ℝ) ≤ 3 / 2) hd.2.2
  refine ⟨heatParticles_solution N ht hp, heatParticles_initial N ht.le τ 1,
    div_pos (heatLower_pos _ hs.1) (by norm_num), ?_, ?_⟩
  · apply le_trans _ ha.1
    apply ENNReal.ofReal_le_ofReal
    rw [hd.1]
    unfold A
    exact le_of_eq (by ring)
  · apply le_trans ha.2
    apply ENNReal.ofReal_le_ofReal
    rw [viscosityRate, hd.1]
    have hl := div_le_self (by positivity : 0 ≤ (1 : ℝ) / 4 / N)
      (by linarith [hd.2.1] : 1 ≤ 2 * τ)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (sq_nonneg L)) hs.1.le).trans ?_
    unfold B
    exact le_of_eq (by ring)

/-- A bound of smaller order is impossible even on the side
of the diffusivity comparison required by Theorem 1. -/
theorem heatParticles_not_little_o (ht : 0 < t) (hs : s ∈ Ioc 0 t) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 0 < N →
      1 < aboveDiffusion N ∧
      ENNReal.ofReal (A / N) ≤ particleKL (torusVolume 2)
        (heatParticles N (aboveDiffusion N) t s) (heatProfile 1 s) := by
  refine ⟨heatLower (3 / 2) s / 4, div_pos (heatLower_pos _ hs.1) (by norm_num), fun N hN => ?_⟩
  exact ⟨aboveDiffusion_gt hN, (heatParticles_rate hN ht hs (Or.inr rfl)).2.2.2.1⟩

end JabinWang.Checks
