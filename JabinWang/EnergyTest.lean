import JabinWang.LevelCosts
import JabinWang.FisherL1

/-!
# A quadratic cost on periodic tests
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace EnergyTest

open Level

variable {d : ℕ} {φ k : Cell d → ℝ} {p q a b A B C : ℝ}

def lengthSq (φ : Cell d → ℝ) (x : Cell d) := ∑ j, (cellPartial j φ x) ^ 2

def energy (φ : Cell d → ℝ) (x : Cell d) := φ x ^ 2 + lengthSq φ x

def cost (φ : Cell d → ℝ) := ∫ x, energy φ x ∂torusVolume d

theorem square_test (hφ : PeriodicTest φ) : PeriodicTest (fun x => φ x ^ 2) :=
  ⟨hφ.1.pow 2,fun z x => congrArg (· ^ 2) (hφ.2 z x)⟩

theorem lengthSq_nonneg (φ : Cell d → ℝ) (x : Cell d) : 0 ≤ lengthSq φ x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_nonneg (φ : Cell d → ℝ) (x : Cell d) : 0 ≤ energy φ x :=
  add_nonneg (sq_nonneg _) (lengthSq_nonneg _ _)

theorem cost_nonneg (φ : Cell d → ℝ) : 0 ≤ cost φ := integral_nonneg (energy_nonneg _)

theorem lengthSq_integrable (hφ : PeriodicTest φ) :
    Integrable (lengthSq φ) (torusVolume d) :=
  integrable_finset_sum _ fun j _ => (square_test (hφ.partial j)).integrable

theorem energy_integrable (hφ : PeriodicTest φ) :
    Integrable (energy φ) (torusVolume d) :=
  (square_test hφ).integrable.add (lengthSq_integrable hφ)

theorem cost_eq (hφ : PeriodicTest φ) :
    cost φ = (∫ x, φ x ^ 2 ∂torusVolume d) +
      ∑ j, ∫ x, (cellPartial j φ x) ^ 2 ∂torusVolume d := by
  unfold cost energy
  rw [integral_add (square_test hφ).integrable (lengthSq_integrable hφ)]
  exact congrArg (_ + ·) (integral_finset_sum _ fun j _ => (square_test (hφ.partial j)).integrable)

theorem grid_sq (φ : Cell d → ℝ) (x : Cell d) :
    gridCost φ x ^ 2 ≤ 2 * (d + 1) * energy φ x := by
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1:ℝ))
    (fun j => |cellPartial j φ x|)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,sq_abs] at hs
  change (∑ j, |cellPartial j φ x|) ^ 2 ≤ (d:ℝ) * lengthSq φ x at hs
  have hl := lengthSq_nonneg φ x
  simp only [gridCost,Real.norm_eq_abs,energy]
  nlinarith [sq_nonneg (|φ x| - ∑ j, |cellPartial j φ x|),
    sq_abs (φ x),mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg (φ x))]

end EnergyTest

end

end JabinWang
