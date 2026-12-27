import Checks.LacunaryTruncation
import JabinWang.Pearson
import JabinWang.SingularObservation

/-!
# Relative entropy of the finite approximations under a change of viscosity
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


variable {N : ℕ}

theorem pearson_cost (hτ : 0 ≤ τ) (ht : 0 ≤ t) (m : ℕ) (x : Cell 2) :
    (truncation m τ t x - density τ t x)^2 / density τ t x ≤ 8/49 / 64^m := by
  have hs := sq_le_sq.mpr ((tail hτ ht m x).trans (le_abs_self _))
  have hl := (limits hτ t x).1
  have hp : 0 < density τ t x := (by norm_num : (0:ℝ) < 1/2).trans_le hl
  rw [div_le_iff₀ hp]
  refine hs.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl
    (by positivity : (0:ℝ) ≤ 8/49 / 64^m)))
  rw [mul_pow, ← pow_mul, mul_comm m, pow_mul, show ((1:ℝ)/8)^2 = 1/64 by norm_num,
    div_pow (1:ℝ) 64 m, one_pow]
  ring

theorem initial (hN : 0 < N) (hτ : 0 ≤ τ) (σ : ℝ) (m : ℕ) :
    particleKL (torusVolume 2) (productDensity N (truncation m τ 0)) (density σ 0) ≤
      ENNReal.ofReal (8/49 / 64^m) := by
  have he : density σ 0 = density τ 0 := by ext x; simp [density, mode, amplitude]
  rw [he]
  have hs := trunc_smooth hτ m 0
  have hr : Continuous (density τ 0) :=
    (continuous hτ).comp (f := fun x : Cell 2 => (0,x)) (continuous_const.prodMk continuous_id)
  have hp (x : Cell 2) : 0 < density τ 0 x :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (limits hτ 0 x).1
  have hi := SingularFlow.cell_integrable ((((hs.slice 0).1.continuous.sub hr).pow 2).div hr
    (fun x => (hp x).ne'))
  refine (particleKL_tensor_le_pearson hN
    (ae_of_all _ fun x => le_trans (by norm_num : (0:ℝ) ≤ 1/2)
      (trunc_bounds hτ le_rfl m x).1) (ae_of_all _ hp)
    (hs.mass 0 (by simp)) (mass hτ 0) hi).trans (ENNReal.ofReal_le_ofReal ?_)
  simpa using integral_mono hi (integrable_const _) (pearson_cost hτ le_rfl m)

theorem initial_rate (hN : 0 < N) (hτ : 0 ≤ τ) (σ : ℝ) :
    particleKL (torusVolume 2) (productDensity N (truncation N τ 0)) (density σ 0) ≤
      ENNReal.ofReal (8/49 / N) := by
  have hn : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  refine (initial hN hτ σ N).trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (hn.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _))

end Checks.Lacunary

end JabinWang
