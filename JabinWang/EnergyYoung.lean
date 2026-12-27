import JabinWang.YoungSquare
import JabinWang.RelativeSlice

/-!
# The convolution term in the square energy of a signed density
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

open RelativeFlow

variable {d : ℕ} {B C B' C' τ σ L M R : ℝ} {p q f g a : Cell d → ℝ}
  {V W P Q : Fin d → Cell d → ℝ}

noncomputable def normOne (k : Cell d → ℝ) : ℝ := ∫ x, |k x| ∂torusVolume d

theorem normOne_nonneg (k : Cell d → ℝ) : 0 ≤ normOne k :=
  integral_nonneg fun _ => abs_nonneg _

variable {ι : Type*} {κ : CellAction d ι} {i : ι} {k : Cell d → ℝ}

theorem convolution_sub (hk : KernelDensity κ i k)
    (hp : BoundedObservable p) (hq : BoundedObservable q) (x : Cell d) :
    cellConvolution k p x - cellConvolution k q x =
      cellConvolution k (fun y => p y - q y) x := by
  unfold cellConvolution
  simp_rw [mul_sub]
  exact (integral_sub (hp.weighted (hk.left x)) (hq.weighted (hk.left x))).symm

/-- An L¹ kernel paired against two copies of the density difference
and a bounded factor. -/
theorem convolution_pair (hk : KernelDensity κ i k) (hp : BoundedObservable p)
    (hb : ∀ x, |a x| ≤ B) :
    |∫ x, cellConvolution k p x * a x * p x ∂torusVolume d| ≤
      normOne k * B * ∫ x, p x ^ 2 ∂torusVolume d := by
  let m := torusVolume d
  let w := cellConvolution k p
  have hB := (abs_nonneg _).trans (hb 0)
  have hi := hp.integrable m
  have hs : Integrable (fun x => p x ^ 2) m := by
    simp only [sq]
    exact hp.weighted hi
  obtain ⟨hw,hc⟩ := convolution_square hk hi hs
  have hw' : Integrable (fun x => |w x| * |p x|) m := hp.norm.weighted (convolution_L1 hk hi).abs
  have h := integral_sqrt_mul_sqrt_le hw hs (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ => sq_nonneg _)
  simp only [Real.sqrt_sq_eq_abs] at h
  have hj := h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq
    (show 0 ≤ ∫ x, |k x| ∂torusVolume d from normOne_nonneg k),mul_assoc,
    Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hj
  have hl : |∫ x, w x * a x * p x ∂m| ≤ B * ∫ x, |w x| * |p x| ∂m := by
    rw [← Real.norm_eq_abs,← integral_const_mul]
    apply norm_integral_le_of_norm_le (hw'.const_mul B)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_mul,mul_comm |w x|,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine (hl.trans (mul_le_mul_of_nonneg_left hj hB)).trans_eq ?_
  rw [← mul_assoc,mul_comm B,normOne]

end FlowEnergy

end JabinWang
