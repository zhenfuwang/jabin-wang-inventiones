import JabinWang.PairSobolev

/-!
# Vector operations on weak two-particle tests

Work on one spatial slice at a time. Local integrability of the
distributional derivatives follows from the essential bounds.
-/

namespace JabinWang
open MeasureTheory Finset

variable {d : ℕ} {φ ψ : (Fin 2 → Cell d) → ℝ}
  {D H : Fin d → (Fin 2 → Cell d) → ℝ} {M P : ℝ}

private theorem sum_sq_add_bound {u v : Fin d → ℝ} (hm : 0 ≤ M) (hp : 0 ≤ P)
    (hu : ∑ j, u j ^ 2 ≤ M ^ 2) (hv : ∑ j, v j ^ 2 ≤ P ^ 2) :
    ∑ j, (u j + v j) ^ 2 ≤ (M + P) ^ 2 := by
  have hc : ∑ j, u j * v j ≤ M * P := by
    apply le_of_sq_le_sq _ (mul_nonneg hm hp)
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq univ u v).trans
      (mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
  exact add_le_add (add_le_add hu (mul_le_mul_of_nonneg_left hc (by norm_num))) hv

private theorem pair_local {f : (Fin 2 → Cell d) → ℝ}
    (hm : Measurable f) (hb : ∀ᵐ x ∂volume, |f x| ≤ M) :
    LocallyIntegrable f volume :=
  (locallyIntegrable_const M).mono hm.aestronglyMeasurable
    (hb.mono fun _ hx => hx.trans (Real.le_norm_self _))

theorem PairSlice.add (h : PairSlice φ D M) (k : PairSlice ψ H P) :
    PairSlice (φ + ψ) (D + H) (M + P) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, h.measurable.add k.measurable,
    fun j => (h.gradient j).add (k.gradient j),
    fun a x => congrArg₂ (· + ·) (h.periodic a x) (k.periodic a x), ?_, ?_⟩
  · intro j g hg hs
    let v : Fin 2 → Cell d := Pi.single 0 (Pi.single j 1)
    have hd : Continuous (fun x => fderiv ℝ g x v) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    have hi {f : (Fin 2 → Cell d) → ℝ} {A : Fin d → (Fin 2 → Cell d) → ℝ}
        {B : ℝ} (hf : PairSlice f A B) :
        Integrable (fun x => f x * fderiv ℝ g x v) volume ∧
          Integrable (fun x => A j x * g x) volume :=
      ⟨(pair_local hf.measurable (hf.bound.mono fun _ hx => hx.1)).integrable_smul_right_of_hasCompactSupport
        hd (hs.fderiv_apply ℝ v),
        (pair_local (hf.gradient j) (hf.component j)).integrable_smul_right_of_hasCompactSupport
          hg.continuous hs⟩
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (hi h).1 (hi k).1, integral_add (hi h).2 (hi k).2,
      h.weak j g hg hs, k.weak j g hg hs, neg_add]
  · filter_upwards [h.bound, k.bound] with x hx hy
    exact ⟨(abs_add_le _ _).trans (add_le_add hx.1 hy.1),
      sum_sq_add_bound (u := fun j => D j x) (v := fun j => H j x)
        h.nonneg k.nonneg hx.2 hy.2⟩

theorem PairSlice.smul (h : PairSlice φ D M) (r : ℝ) :
    PairSlice (r • φ) (r • D) (|r| * M) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg, h.measurable.const_mul _,
    fun j => (h.gradient j).const_mul _, fun a x => congrArg (r * ·) (h.periodic a x), ?_, ?_⟩
  · intro j g hg hs
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, h.weak j g hg hs, mul_neg]
  · filter_upwards [h.bound] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_pow, sq_abs, ← mul_sum]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 (abs_nonneg _),
      mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)⟩

end JabinWang
