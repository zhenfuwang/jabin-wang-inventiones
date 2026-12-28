import JabinWang.CurvatureColumn
import JabinWang.RemainderBound
import JabinWang.ReferenceRatios

/-!
# A Frobenius envelope for the Hessian term in Lemma 3
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {f : Cell d → ℝ} {A : ℝ}
  {μ : Measure (ℝ × (Fin N → Cell d))} [IsProbabilityMeasure μ]

/-- Euclidean norm of the flattened array of second derivatives. -/
noncomputable def hessianLength (H : Fin (d*d) → Cell d → ℝ) (x : Cell d) : ℝ :=
  Real.sqrt (∑ k, H k x ^ 2)

theorem hessianLength_sq (H : Fin (d*d) → Cell d → ℝ) (x : Cell d) :
    hessianLength H x ^ 2 = ∑ k, H k x ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem hessianLength_entry (H : Fin (d*d) → Cell d → ℝ) (k : Fin (d*d)) (x : Cell d) :
    |H k x| ≤ hessianLength H x := by
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [hessianLength_sq]
  exact single_le_sum (f := fun i => H i x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)

theorem DiagonalPotential.translated_bound (hw : DiagonalPotential κ W K) (x y) :
    ∑ k, translatedMatrix W k x y ^ 2 ≤ K ^ 2 := by
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simpa only [translatedMatrix,Equiv.symm_apply_apply] using hw.bound (x-y)

namespace FirstOrder

/-- Subtraction of the divergence takes place before centering in y. -/
noncomputable def curvaturePair (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (W : Fin d → Fin d → Cell d → ℝ) (f : Cell d → ℝ) (x y : Cell d) : ℝ :=
  (∑ k, translatedMatrix W k x y * ratio D r k x) - f (x-y)

noncomputable def curvatureEnvelope (D : InteractionFields (Cell d) d) (r : Cell d → ℝ)
    (K B : ℝ) (x : Cell d) : ℝ :=
  K * (hessianLength D.hess x / r x) + B

namespace Slice

theorem lower_le_one (h : Slice D r c G) : c ≤ 1 := by
  have ha := integral_mono (integrable_const c) h.spatial.choose_spec.density.first.1 h.lower
  simpa [h.mass] using ha

theorem curvature_growth (h : Slice D r c G)
    (hg : LpGrowth (torusVolume d) (hessianLength D.hess) A) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    LpGrowth (law r) (curvatureEnvelope D r K B) (K * (A / c) + B) := by
  haveI := h.probability
  have hm : Measurable (hessianLength D.hess) :=
    (Finset.measurable_sum _ fun k _ => (h.spatial.choose_spec.hess k).measurable.pow_const
      (2 : ℕ)).sqrt
  have ht := hg.div_density (fun _ => Real.sqrt_nonneg _) hm h.positive h.lower h.continuous.measurable
  have hc : 1 ≤ 1 / c := (le_div_iff₀ h.positive).mpr (by simpa using h.lower_le_one)
  rw [max_eq_right hc,one_div,inv_mul_eq_div] at ht
  change LpGrowth (law r) (fun x => hessianLength D.hess x / r x) (A / c) at ht
  exact (ht.const_mul hK).add_const hB

theorem curvature_bound (h : Slice D r c G) (hw : DiagonalPotential κ W K)
    (hd : DiagonalDensity (kernelDiv κ) (fun _ => f) B) (x y : Cell d) :
    |curvaturePair D r W f x y| ≤ curvatureEnvelope D r K B x := by
  refine (abs_sub _ _).trans (add_le_add ?_ (hd.entry () _))
  simp only [ratio,← mul_div_assoc,← sum_div,abs_div,abs_of_pos (h.pos x),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (h.pos x).le
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hw.nonneg (Real.sqrt_nonneg _))
  rw [mul_pow,hessianLength_sq]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun k => translatedMatrix W k x y)
    (fun k => D.hess k x)).trans (mul_le_mul_of_nonneg_right (hw.translated_bound x y)
      (sum_nonneg fun _ _ => sq_nonneg _))

end Slice
end FirstOrder
end JabinWang
