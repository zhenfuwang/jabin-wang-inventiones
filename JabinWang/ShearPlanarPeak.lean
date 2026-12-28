import JabinWang.ShearEnergyLaplace
import JabinWang.GreenPairLimit

/-!
# Logarithmic peaks of small relative energy on a two-dimensional cell
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}


variable {a b δ r L : ℝ}

theorem square_at_pole (m : ℕ) : square (-offset m) = 0 := by
  have he := square_global (-offset m)
  rw [neg_add_cancel,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  exact le_antisymm he (square_nonneg _)

theorem log_max (hδ : 0 < δ) (y : Cell m) :
    logBarrier δ y ≤ logBarrier δ (-offset m) := by
  rw [logBarrier,logBarrier,shifted,shifted,square_at_pole,add_zero]
  exact sub_le_sub_left (log_le_log hδ (le_add_of_nonneg_right (square_nonneg y))) _

theorem planar_lap (hδ : 0 < δ) (y : Cell 2) :
    -(Waves.k ^ 2) ≤ -lap (logBarrier δ) y := by
  have hs := source_lower hδ (le_refl 0) y
  have he : barrier δ 0 y = 1 := by simp [barrier]
  rw [he] at hs
  norm_num only [Nat.cast_ofNat,zero_add,mul_one,sub_self,zero_mul] at hs
  have hu : -1 ≤ source δ 0 y := by linarith [charge_nonneg hδ le_rfl y]
  rw [logBarrier_source hδ]
  simpa using mul_le_mul_of_nonneg_left hu (sq_nonneg Waves.k)

theorem planar_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1,
      EnergyTest.cost (logBarrier (m := 2) δ) ≤ logBarrier δ (-offset 2) * C := by
  obtain ⟨D,hD,hd⟩ := potential_mean_bound (by decide : 1 < 2)
  have hk := Waves.k_pos
  refine ⟨D + Waves.k^2,by positivity,fun δ hδ => ?_⟩
  have hu := cost_le_of_lap (logBarrier_test 2 hδ.1) (logBarrier_nonneg hδ)
    (log_max hδ.1) (sq_nonneg Waves.k) (planar_lap hδ.1)
  have hb := hd _ hδ
  rw [show poleOrder 2 = 0 by norm_num [poleOrder]] at hb
  rw [show potential (m := 2) δ 0 = logBarrier δ by rw [potential,if_pos rfl]] at hb
  exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl)
    (logBarrier_nonneg hδ _))

/-- Evaluation at the pole has no uniform squared H¹ bound. -/
theorem planar_peak (B : ℝ) :
    ∃ u : Cell 2 → ℝ, PeriodicTest u ∧ B * EnergyTest.cost u < u (-offset 2) ^ 2 := by
  obtain ⟨C,hC,h⟩ := planar_cost
  have ht := potential_at_pole (s := 0) le_rfl (square_at_pole 2)
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_atTop (|B| * C))).exists
  rw [potential,if_pos rfl] at hn
  have he := h _ (scale_mem n)
  refine ⟨_,logBarrier_test _ (scale_mem n).1,?_⟩
  have hl := (show 0 ≤ |B| * C by positivity).trans_lt hn
  refine (mul_le_mul (le_abs_self B) he (EnergyTest.cost_nonneg _) (abs_nonneg _)).trans_lt ?_
  rw [sq,mul_left_comm]
  exact mul_lt_mul_of_pos_left hn hl

end Shear

end

end JabinWang
