import JabinWang.TensorKernel
import JabinWang.ReferenceRatios
import JabinWang.ProductDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The first cancellation in (35) for the divergence-free part

The weak double divergence identity tests the uncentered matrix field
against the Hessian of the reference density. Fubini transfers this
identity to the convolution term. The change of law cancels the density
in the denominator of the Hessian ratio.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {m : ℕ} {ν μ : Measure X}
  {V : Fin m → X → X → ℝ} {H : Fin m → X → ℝ} {B A : ℝ}

/-- The weak testing identity survives subtracting the row mean. -/
theorem centered_matrix_column [SigmaFinite ν] [IsProbabilityMeasure μ]
    (hV : ∀ k, Measurable (Function.uncurry (V k))) (hb : ∀ k z y, |V k z y| ≤ B)
    (hH : ∀ k, Measurable (H k)) (hA : LpGrowth ν (fun z => ∑ k, |H k z|) A)
    (hcol : ∀ y, (∫ z, ∑ k, V k z y * H k z ∂ν) = 0) (y : X) :
    (∫ z, ∑ k, rowFluctuation μ (V k) z y * H k z ∂ν) = 0 := by
  let F (z w : X) := ∑ k, V k z w * H k z
  have hi (k : Fin m) : Integrable (H k) ν := by
    have hgi : Integrable (fun z => ∑ i, |H i z|) ν := by
      rw [← memLp_one_iff_integrable]
      simpa using (hA 1 le_rfl).1
    apply hgi.mono' (hH k).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact single_le_sum (f := fun i => |H i z|) (fun _ _ => abs_nonneg _) (mem_univ k)
  have hprod : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine integrable_finset_sum (f := fun k (p : X × X) => V k p.1 p.2 * H k p.1)
      univ fun k _ => ?_
    exact ((hi k).comp_fst μ).bdd_mul (hV k).aestronglyMeasurable
      ⟨B, fun p => by simpa only [Real.norm_eq_abs] using hb k p.1 p.2⟩
  have hfy : Integrable (fun z => F z y) ν := by
    refine integrable_finset_sum univ fun k _ => ?_
    exact (hi k).bdd_mul (hV k).of_uncurry_right.aestronglyMeasurable
      ⟨B, fun z => by simpa only [Real.norm_eq_abs] using hb k z y⟩
  have he (z : X) : (∑ k, rowFluctuation μ (V k) z y * H k z) =
      F z y - ∫ w, F z w ∂μ := by
    have hj (k : Fin m) : Integrable (V k z) μ :=
      (integrable_const B).mono' (hV k).of_uncurry_left.aestronglyMeasurable
        (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using hb k z w)
    unfold F
    rw [integral_finset_sum univ (fun k _ => (hj k).mul_const (H k z))]
    simp only [rowFluctuation, sub_mul, sum_sub_distrib, integral_mul_const]
  simp_rw [he]
  have hj : Integrable (fun z => ∫ w, F z w ∂μ) ν := hprod.integral_prod_left
  rw [integral_sub hfy hj, integral_integral_swap hprod]
  simp [F, hcol]

/-- Under the reference law the Hessian ratio gives the same column
integral as the original Hessian under the base measure. -/
theorem hessian_column_zero [SigmaFinite ν] {r : X → ℝ}
    (hr : ∀ z, 0 < r z) (hrm : Measurable r) (hm : ∫ z, r z ∂ν = 1)
    (hV : ∀ k, Measurable (Function.uncurry (V k))) (hb : ∀ k z y, |V k z y| ≤ B)
    (hH : ∀ k, Measurable (H k)) (hA : LpGrowth ν (fun z => ∑ k, |H k z|) A)
    (hcol : ∀ y, (∫ z, ∑ k, V k z y * H k z ∂ν) = 0) (y : X) :
    let μ := ν.withDensity fun z => ENNReal.ofReal (r z)
    (∫ z, ∑ k, rowFluctuation μ (V k) z y * (H k z / r z) ∂μ) = 0 := by
  let μ := ν.withDensity fun z => ENNReal.ofReal (r z)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_of_mass (fun z => (hr z).le) hm
  have he (z : X) : r z * (∑ k, rowFluctuation μ (V k) z y * (H k z / r z)) =
      ∑ k, rowFluctuation μ (V k) z y * H k z := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [mul_left_comm, mul_div_cancel₀ _ (hr z).ne']
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul hrm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hr _).le, smul_eq_mul]
  exact (integral_congr_ae (ae_of_all _ he)).trans (centered_matrix_column hV hb hH hA hcol y)

end JabinWang
