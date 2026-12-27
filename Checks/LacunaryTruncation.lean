import Checks.LacunaryDensity
import JabinWang.SmoothReference

/-!
# Smooth finite Fourier sums and an explicit tail estimate
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


noncomputable def weight (σ t : ℝ) (n : ℕ) := gain n * exp (-(frequency n)^2 * σ * t)

noncomputable def truncation (m : ℕ) (σ t : ℝ) (x : Cell 2) :=
  1 + ∑ n ∈ Finset.range m, weight σ t n * wave n x

theorem trunc_eq (ht : 0 ≤ t) (m : ℕ) (σ : ℝ) (x : Cell 2) :
    truncation m σ t x = 1 + ∑ n ∈ Finset.range m, mode σ t n x := by
  simp only [truncation, mode, weight, amplitude, max_eq_left ht]

theorem trunc_bounds (hσ : 0 ≤ σ) (ht : 0 ≤ t) (m : ℕ) (x : Cell 2) :
    1/2 ≤ truncation m σ t x ∧ truncation m σ t x ≤ 3/2 := by
  have hb := norm_sum_le_of_le (Finset.range m) (fun n _ => mode_bound hσ t n x)
  have he := hb.trans ((gains.summable.sum_le_tsum _ (fun n _ => (gain_pos n).le)).trans_eq
    gains.tsum_eq)
  rw [Real.norm_eq_abs, abs_le] at he
  rw [trunc_eq ht]
  constructor <;> linarith

theorem trunc_smooth (hσ : 0 ≤ σ) (m : ℕ) (T : ℝ) :
    SmoothReference (truncation m σ) T (1/2) := by
  refine ⟨?_, fun t b x => ?_, fun _ ht x => (trunc_bounds hσ ht.1 m x).1, fun t _ => ?_⟩
  · refine contDiff_const.add (ContDiff.sum
      (f := fun n (z : ℝ × Cell 2) => weight σ z.1 n * wave n z.2)
      (s := Finset.range m) fun n _ => ?_)
    unfold weight wave
    fun_prop
  · simp only [truncation, (test _).2 b x]
  · have hi (n : ℕ) (_ : n ∈ Finset.range m) :=
      (test n).integrable.const_mul (weight σ t n)
    unfold truncation
    rw [integral_add (integrable_const _) (integrable_finset_sum _ hi), integral_finset_sum _ hi]
    simp [integral_const_mul, mean]

theorem tail (hσ : 0 ≤ σ) (ht : 0 ≤ t) (m : ℕ) (x : Cell 2) :
    |truncation m σ t x - density σ t x| ≤ 2/7 * (1/8)^m := by
  have he : HasSum (fun n => gain (n+m)) (2/7 * (1/8)^m) := by
    simpa only [gain, pow_add, mul_assoc] using gains.mul_right ((1/8)^m)
  have hb : Summable (fun n => mode σ t (n+m) x) :=
    he.summable.of_norm_bounded fun n => mode_bound hσ _ _ _
  rw [trunc_eq ht, density, ← (series hσ t x).sum_add_tsum_nat_add m,
    add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hb.norm).trans
    ((hb.norm.tsum_le_tsum (fun n => mode_bound hσ _ _ _) he.summable).trans_eq he.tsum_eq)

end Checks.Lacunary

end JabinWang
