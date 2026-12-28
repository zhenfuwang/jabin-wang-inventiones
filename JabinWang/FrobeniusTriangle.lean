import JabinWang.FrobeniusAttained
import JabinWang.KernelAddition

/-!
# The triangle inequality for the attained negative norm
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d : ℕ} {ι : Type*} [Fintype ι] {P : CellAction d ι}
  {V : ι → Fin d → Cell d → ℝ} {A B : ℝ} {κ : KernelDistribution d}

variable {Q : CellAction d ι} {W : ι → Fin d → Cell d → ℝ}

theorem FrobeniusPotential.add (h : FrobeniusPotential P V A)
    (k : FrobeniusPotential Q W B) :
    FrobeniusPotential (P + Q) (V + W) (A + B) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,?_,
    fun a j => (h.measurable a j).add (k.measurable a j),
    fun a j b => (h.periodic a j b).add (k.periodic a j b),?_⟩
  · intro a φ hφ
    have hi (j) := (hφ.partial j).integrable_mul_right (Integrable.of_bound
      (h.measurable a j).aestronglyMeasurable A (ae_of_all _ (h.entry a j)))
    have hj (j) := (hφ.partial j).integrable_mul_right (Integrable.of_bound
      (k.measurable a j).aestronglyMeasurable B (ae_of_all _ (k.entry a j)))
    simp only [Pi.add_apply,h.action a φ hφ,k.action a φ hφ,add_mul,
      fun j => integral_add (hi j) (hj j),sum_add_distrib,neg_add]
  · intro x
    have hc : ∑ a, ∑ j, V a j x * W a j x ≤ A * B := by
      refine le_of_sq_le_sq ?_ (mul_nonneg h.nonneg k.nonneg)
      have hs := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ)
        (fun z : ι × Fin d => V z.1 z.2 x) (fun z => W z.1 z.2 x)
      simp only [sum_product] at hs
      rw [mul_pow]
      exact hs.trans (mul_le_mul (h.bound x) (k.bound x)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    simp only [Pi.add_apply,add_sq,mul_assoc,sum_add_distrib,← mul_sum]
    exact add_le_add (add_le_add (h.bound x)
      (mul_le_mul_of_nonneg_left hc (by norm_num))) (k.bound x)

theorem FrobeniusPotential.neg (h : FrobeniusPotential P V A) :
    FrobeniusPotential (-P) (-V) A := by
  refine ⟨h.nonneg,?_,fun a j => (h.measurable a j).neg,fun a j b x =>
    congrArg Neg.neg (h.periodic a j b x),fun x => ?_⟩
  · intro a φ hφ
    simp only [Pi.neg_apply,h.action a φ hφ,neg_mul,integral_neg,sum_neg_distrib]
  · simpa only [Pi.neg_apply,neg_sq] using h.bound x

theorem frobeniusNegativeNorm_sub_le (h : NegSobolev P) (k : NegSobolev Q) :
    frobeniusNegativeNorm (P-Q) ≤ frobeniusNegativeNorm P + frobeniusNegativeNorm Q := by
  obtain ⟨V,hv⟩ := h.frobenius_attained
  obtain ⟨W,hw⟩ := k.frobenius_attained
  rw [sub_eq_add_neg]
  exact FrobeniusSize.norm_le ⟨_,hv.add hw.neg⟩
end JabinWang
