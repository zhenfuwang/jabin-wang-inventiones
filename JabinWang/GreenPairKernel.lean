import JabinWang.GreenUniformStart
import JabinWang.ShearInverseBound

/-!
# Symmetric regularizations of the periodic Green kernel
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Metric Concentration

variable {n k : ℕ}

/-- The two inputs are transverse positions. The shift places the
singularity of the limiting potential on their diagonal. -/
def pair (n : ℕ) (x y : Cell m) :=
  potential (scale n) (poleOrder m) (x + (-offset m - y))

theorem pair_nonneg (n : ℕ) (x y : Cell m) : 0 ≤ pair n x y :=
  potential_nonneg (scale_mem n) _ _

theorem pair_test (n : ℕ) (y : Cell m) : PeriodicTest (fun x => pair n x y) :=
  (potential_test m (scale_mem n).1 (poleOrder m)).shift (-offset m - y)

theorem pair_continuous (m n : ℕ) : Continuous (Function.uncurry (pair (m := m) n)) :=
  (potential_test m (scale_mem n).1 (poleOrder m)).1.continuous.comp
    (continuous_fst.add (continuous_const.sub continuous_snd))

theorem pair_bound (m n : ℕ) : ∃ B, ∀ x y : Cell m, ‖pair n x y‖ ≤ B := by
  obtain ⟨B,hB⟩ := (potential_test m (scale_mem n).1 (poleOrder m)).bounded
  exact ⟨B,fun _ _ => hB _⟩

theorem potential_even (δ s : ℝ) (x : Cell m) : potential δ s (-x) = potential δ s x := by
  have he : square (-x) = square x := by
    simp only [square,cosine,Pi.neg_apply,neg_mul,Real.cos_neg]
  simp only [potential,logBarrier,barrier,shifted,he,ite_apply,Pi.smul_apply,Pi.add_apply]

theorem pair_symm (n : ℕ) (x y : Cell m) : pair n x y = pair n y x := by
  have ho : (fun _ : Fin m => ((1 : ℤ) : ℝ)) = -offset m - offset m := by
    ext i
    simp only [Pi.sub_apply,Pi.neg_apply,offset,Int.cast_one]
    ring
  have hv := (potential_test m (scale_mem n).1 (poleOrder m)).2 (fun _ => 1)
    (-(x + (-offset m - y)))
  rw [ho,show -(x + (-offset m - y)) + (-offset m - offset m) = y + (-offset m - x)
    by abel,potential_even] at hv
  exact hv.symm

theorem scale_antitone : Antitone scale := by
  intro n k h
  have hs : stepSize k ≤ stepSize n := one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (Nat.cast_le.mpr h) _)
  exact pow_le_pow_left₀ (width_pos k).le (div_le_div_of_nonneg_right hs (by norm_num)) 2

theorem pair_mono (hm : 1 < m) (x y : Cell m) : Monotone (fun n => pair n x y) := by
  intro n k h
  let z := x + (-offset m - y)
  have hz : shifted (scale k) z ≤ shifted (scale n) z :=
    add_le_add_right (scale_antitone h) _
  have hn := shifted_pos (scale_mem k).1 z
  change potential (scale n) (poleOrder m) z ≤ potential (scale k) (poleOrder m) z
  rcases (pole_nonneg hm).eq_or_lt with hs|hs
  · rw [← hs,potential,if_pos rfl,potential,if_pos rfl,logBarrier,logBarrier]
    exact sub_le_sub_left (Real.log_le_log hn hz) _
  rw [potential_eq hs.ne',potential_eq hs.ne']
  exact div_le_div_of_nonneg_right (sub_le_sub
    (Real.rpow_le_rpow_of_nonpos hn hz (neg_nonpos.mpr hs.le)) le_rfl) hs.le

end Shear.Green

end

end JabinWang
