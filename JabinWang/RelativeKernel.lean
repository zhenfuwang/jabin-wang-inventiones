import JabinWang.RelativeMoments
import JabinWang.ReflectedSobolev

/-!
# Sharp negative Sobolev control of differences of singular convolutions
-/

namespace JabinWang
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology


open Finset
open RelativeFlow

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {p q : Cell d → ℝ}
  {P Q : Fin d → Cell d → ℝ}

/-- The extension to periodic W¹,¹ is Lipschitz in the gradient seminorm.
The estimate uses the infimum over potentials, even when it is zero. -/
theorem NegSobolev.sobolev_gap (h : NegSobolev A) (i : ι)
    (hp : TorusW11 p P) (hq : TorusW11 q Q) :
    |sobolevAction A i p - sobolevAction A i q| ≤
      negativeNorm A * ∑ j, distance (P j) (Q j) := by
  let m := ∑ j, distance (P j) (Q j)
  have hm : 0 ≤ m := sum_nonneg fun _ _ => distance_nonneg _ _
  have he (b : ℝ) (hb : PotentialSize A b) :
      |sobolevAction A i p - sobolevAction A i q| ≤ b * m := by
    obtain ⟨_,V,hV,hs⟩ := hb
    have hv (j) : MemLp (V i j) ∞ (torusVolume d) :=
      memLp_top_of_bound (hs i j).1.aestronglyMeasurable b (hs i j).2.2
    rw [sobolevAction,sobolevAction,(hp.by_parts hv (hV i)).limUnder_eq,
      (hq.by_parts hv (hV i)).limUnder_eq, neg_sub_neg, abs_sub_comm, ← sum_sub_distrib]
    unfold m
    rw [Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have hi : Integrable (fun x => V i j x * P j x) (torusVolume d) :=
      (hp.integrable_grad j).mul_of_top_right (hv j)
    have hj : Integrable (fun x => V i j x * Q j x) (torusVolume d) :=
      (hq.integrable_grad j).mul_of_top_right (hv j)
    rw [← integral_sub hi hj,← Real.norm_eq_abs,distance,← integral_const_mul]
    apply norm_integral_le_of_norm_le
      (((hp.integrable_grad j).sub (hq.integrable_grad j)).norm.const_mul b)
    filter_upwards [(hs i j).2.2] with x hx
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rcases hm.eq_or_lt with hz|hpos
  · obtain ⟨b,hb⟩ := h
    change _ ≤ negativeNorm A * m
    simpa only [← hz,mul_zero] using he b hb
  exact (div_le_iff₀ hpos).mp (le_csInf (show {b | PotentialSize A b}.Nonempty from h)
    fun b hb => (div_le_iff₀ hpos).mpr (he b hb))

/-- Reflection in the convolution introduces no cost in the estimate. -/
theorem NegSobolev.convolution_gap (h : NegSobolev A) (i : ι)
    (hp : TorusW11 p P) (hq : TorusW11 q Q) (x : Cell d) :
    |kernelConvolution A i p x - kernelConvolution A i q x| ≤
      negativeNorm A * ∑ j, distance (P j) (Q j) := by
  rw [hp.convolution_eq,hq.convolution_eq]
  have he (j : Fin d) : distance (fun y => -P j (x - y)) (fun y => -Q j (x - y)) =
      distance (P j) (Q j) := by
    have hper (k : Fin d → ℤ) :
        Function.Periodic (fun y => |P j y - Q j y|) (fun l => (k l : ℝ)) :=
      fun y => by simp only [hp.periodic_grad j k y,hq.periodic_grad j k y]
    simp only [distance,neg_sub_neg,abs_sub_comm (Q j _)]
    exact integral_cell_sub hper x
  simpa only [he] using h.sobolev_gap i (hp.reflect x) (hq.reflect x)

end JabinWang
