import JabinWang.ReferenceSlab

/-!
# From componentwise Hessian bounds to the envelope in Theorem 1

The constant in the paper uses a supremum over exponents. Restricting
that bound to the positive integers and applying the triangle inequality
to the Hessian entries gives the growth rate used by the entropy estimate.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {d : ℕ} {D : InteractionFields (Cell d) d} {A : ℝ}

/-- A common slope for the individual Hessian entries yields a slope for
their sum of absolute values, with a factor counting the entries. -/
theorem hessianGrowth_of_components (hA : 0 ≤ A)
    (h : ∀ k, LpGrowth (torusVolume d) (D.hess k) A) :
    LpGrowth (torusVolume d) (fun x => ∑ k, |D.hess k x|) ((d * d : ℕ) * A) := by
  intro n hn
  let g := fun k x => ‖D.hess k x‖
  have hg (k) : MemLp (g k) (n : ℝ≥0∞) (torusVolume d) := (h k n hn).1.norm
  have he : (fun x => ∑ k, |D.hess k x|) = ∑ k, g k := by
    funext x
    simp only [sum_apply, g, Real.norm_eq_abs]
  rw [he]
  refine ⟨memLp_finset_sum' univ fun k _ => hg k, ?_⟩
  have hn' : 1 ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (eLpNorm_sum_le (fun k _ => (hg k).1) hn').trans ?_
  calc
    _ ≤ ∑ _k : Fin (d * d), ENNReal.ofReal (n * A) := by
      refine sum_le_sum fun k _ => ?_
      rw [ENNReal.le_ofReal_iff_toReal_le (hg k).eLpNorm_ne_top (by positivity)]
      simpa only [g, eLpNorm_norm] using (h k n hn).2
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_left_comm]

/-- A bound uniform in the real exponent supplies the integer moments.
The finiteness of each Sobolev norm alone provides no common slope. -/
theorem hessianGrowth_of_real_exponents (hA : 0 ≤ A)
    (h : ∀ p : ℝ, 1 ≤ p → ∀ k,
      MemLp (D.hess k) (ENNReal.ofReal p) (torusVolume d) ∧
      (eLpNorm (D.hess k) (ENNReal.ofReal p) (torusVolume d)).toReal ≤ p * A) :
    LpGrowth (torusVolume d) (fun x => ∑ k, |D.hess k x|) ((d * d : ℕ) * A) := by
  apply hessianGrowth_of_components hA
  intro k n hn
  simpa only [ENNReal.ofReal_natCast] using h n (by exact_mod_cast hn) k

end JabinWang
