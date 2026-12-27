import JabinWang.CellL1Convolution
import JabinWang.FisherL1

/-!
# The L¹–L² convolution inequality on the periodic cell
-/

namespace JabinWang

open MeasureTheory Real

theorem weighted_square {X : Type*} [MeasurableSpace X] {μ : Measure X} {k g : X → ℝ}
    (hi : Integrable k μ) (hj : Integrable (fun x => |k x| * g x ^ 2) μ) :
    (∫ x, k x * g x ∂μ) ^ 2 ≤ (∫ x, |k x| ∂μ) * (∫ x, |k x| * g x ^ 2 ∂μ) := by
  have hh := integral_sqrt_mul_sqrt_le hi.abs hj
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have he (x) : √|k x| * √(|k x| * g x ^ 2) = ‖k x * g x‖ := by
    rw [Real.sqrt_mul (abs_nonneg _),← mul_assoc,Real.mul_self_sqrt (abs_nonneg _),
      Real.sqrt_sq_eq_abs,Real.norm_eq_abs,abs_mul]
  simp_rw [he] at hh
  have hl := (norm_integral_le_integral_norm _).trans hh
  have ha := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => abs_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)),
    Real.norm_eq_abs,sq_abs] at ha
  exact ha

namespace Inviscid

variable {d : ℕ} {ι : Type*} {κ : CellAction d ι} {i : ι} {k g : Cell d → ℝ}

theorem convolution_square (hk : KernelDensity κ i k)
    (hg : Integrable g (torusVolume d)) (hs : Integrable (fun x => g x ^ 2) (torusVolume d)) :
    Integrable (fun x => cellConvolution k g x ^ 2) (torusVolume d) ∧
    (∫ x, cellConvolution k g x ^ 2 ∂torusVolume d) ≤
      (∫ x, |k x| ∂torusVolume d) ^ 2 * ∫ x, g x ^ 2 ∂torusVolume d := by
  let F : CellAction d Unit := fun _ φ => ∫ x, |k x| * φ x ∂torusVolume d
  have ha : KernelDensity F () (fun x => |k x|) :=
    ⟨hk.measurable.norm,fun b x => congrArg abs (hk.periodic b x),hk.integrable.abs,fun _ _ => rfl⟩
  let A := ∫ x, |k x| ∂torusVolume d
  have ht := (convolution_L1 ha hs).const_mul A
  have he : ∀ᵐ x ∂torusVolume d, cellConvolution k g x ^ 2 ≤
      A * cellConvolution (fun y => |k y|) (fun y => g y ^ 2) x := by
    filter_upwards [(convolution_L1_pair ha hs).prod_right_ae] with x hx
    have hl := weighted_square (g := g) (hk.left x) hx
    rw [integral_cell_sub ha.periodic x] at hl
    exact hl
  have hh : Integrable (fun x => cellConvolution k g x ^ 2) (torusVolume d) := by
    refine ht.mono' (((convolution_L1 hk hg).aemeasurable.pow_const 2).aestronglyMeasurable) ?_
    exact he.mono fun x hx => (Real.norm_of_nonneg (sq_nonneg _)).trans_le hx
  refine ⟨hh,(integral_mono_ae hh ht he).trans_eq ?_⟩
  rw [integral_const_mul,convolution_L1_mean ha hs]
  unfold A
  ring

end Inviscid

end JabinWang
