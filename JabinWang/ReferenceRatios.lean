import JabinWang.PairEntropy
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Reference derivatives in the interaction estimates

A positive lower bound on the reference density controls the growth of
the Hessian ratio under the reference law. Bessel's inequality controls
the coordinate contractions in (32) and (39).
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

variable {X : Type*} {d m : ℕ} {c G A : ℝ} {r g : X → ℝ}

section Density
variable [MeasurableSpace X] {ν : Measure X}

/-- Dividing by the reference density and changing measure loses at most
`max 1 (1 / c)`. One denominator cancels against the change of measure. -/
theorem LpGrowth.div_density (hg : LpGrowth ν g A) (hg0 : ∀ z, 0 ≤ g z)
    (hgm : Measurable g) (hc : 0 < c) (hr : ∀ z, c ≤ r z) (hrm : Measurable r) :
    LpGrowth (ν.withDensity fun z => ENNReal.ofReal (r z)) (fun z => g z / r z)
      (max 1 (1 / c) * A) := by
  let D := max 1 (1 / c)
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  intro n hn
  obtain ⟨hi, hb⟩ := hg.const_mul hD0 n hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm : Measurable fun z => g z / r z := hgm.div hrm
  have hle : eLpNorm (fun z => g z / r z) n (ν.withDensity fun z => ENNReal.ofReal (r z)) ≤
      eLpNorm (fun z => D * g z) n ν := by
    rw [eLpNorm_eq_lintegral_rpow_enorm hn0 (by simp),
      eLpNorm_eq_lintegral_rpow_enorm hn0 (by simp)]
    simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    rw [lintegral_withDensity_eq_lintegral_mul ν hrm.ennreal_ofReal (hm.enorm.pow_const _)]
    refine lintegral_mono fun z => ?_
    have hz := hc.trans_le (hr z)
    have h₁ := div_nonneg (hg0 z) hz.le
    have h₂ := mul_nonneg hD0 (hg0 z)
    simp only [Pi.mul_apply, Real.enorm_eq_ofReal h₁, Real.enorm_eq_ofReal h₂,
      ← ENNReal.ofReal_pow h₁, ← ENNReal.ofReal_pow h₂, ← ENNReal.ofReal_mul hz.le]
    apply ENNReal.ofReal_le_ofReal
    have hdiv : g z / r z ≤ D * g z := by
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 z)
      rw [← one_div]
      exact (one_div_le_one_div_of_le hc (hr z)).trans (le_max_right _ _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [pow_succ', pow_succ', ← mul_assoc, mul_div_cancel₀ _ hz.ne']
    exact mul_le_mul (le_mul_of_one_le_left (hg0 z) hD)
      (pow_le_pow_left₀ h₁ hdiv k) (pow_nonneg h₁ k) h₂
  exact ⟨⟨hm.aestronglyMeasurable, hle.trans_lt hi.eLpNorm_lt_top⟩,
    (ENNReal.toReal_mono hi.eLpNorm_ne_top hle).trans hb⟩

/-- The $L^p$ hypothesis for the entries of the Hessian before normalization. -/
theorem hessian_ratio_growth {H : Fin m → X → ℝ}
    (hm : ∀ k, Measurable (H k)) (h : LpGrowth ν (fun x => ∑ k, |H k x|) A)
    (hc : 0 < c) (hr : ∀ z, c ≤ r z) (hrm : Measurable r) :
    LpGrowth (ν.withDensity fun z => ENNReal.ofReal (r z))
      (fun x => ∑ k, |H k x / r x|) (max 1 (1 / c) * A) := by
  have hsum : Measurable fun x => ∑ k, |H k x| :=
    Finset.measurable_sum _ fun k _ => continuous_abs.measurable.comp (hm k)
  simp_rw [abs_div, abs_of_pos (hc.trans_le (hr _)), ← Finset.sum_div]
  exact h.div_density (fun z => sum_nonneg fun _ _ => abs_nonneg _) hsum hc hr hrm

end Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : Fin d → E}

/-- The coordinate directions in the vector term of (39). -/
theorem vector_projection_le (he : Orthonormal ℝ e) (a : E) :
    ∑ k, ⟪a, e k⟫ ^ 2 ≤ ‖a‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm a] using
    he.sum_inner_products_le (s := univ) a

/-- The entry indexed by `(α, β)` tests the score in direction `β`
with coefficient given by the logarithmic derivative in direction `α`. -/
noncomputable def matrixDirections (e : Fin d → E) (b : Fin d → X → ℝ) (k : Fin (d * d))
    (z : X) : E :=
  b (finProdFinEquiv.symm k).1 z • e (finProdFinEquiv.symm k).2

theorem matrix_projection_le {b : Fin d → X → ℝ} (he : Orthonormal ℝ e)
    (hb : ∀ i z, |b i z| ≤ G) (z : X) (a : E) :
    ∑ k, ⟪a, matrixDirections e b k z⟫ ^ 2 ≤ (d * G ^ 2) * ‖a‖ ^ 2 := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [matrixDirections, Equiv.symm_apply_apply, inner_smul_right, mul_pow, ← mul_sum]
  refine (sum_le_sum (fun i _ => mul_le_mul (sq_le_sq.mpr ((hb i z).trans (le_abs_self _)))
    (vector_projection_le he a) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg G))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end JabinWang
