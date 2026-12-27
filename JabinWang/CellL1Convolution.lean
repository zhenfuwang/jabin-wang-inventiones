import JabinWang.InviscidConvolution

/-!
# Testing an integrable periodic kernel convolved with an integrable signed density
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

namespace Inviscid

variable {d : ℕ} {ι : Type*} {κ : CellAction d ι} {i : ι} {k r ψ : Cell d → ℝ}

/-- Fubini for two L¹ factors. The second factor can be an arbitrary
integrable function on the cell, with no condition on its extension. -/
theorem convolution_L1_pair (hk : KernelDensity κ i k) (hr : Integrable r (torusVolume d)) :
    Integrable (fun z : Cell d × Cell d => k (z.1 - z.2) * r z.2)
      ((torusVolume d).prod (torusVolume d)) := by
  have hm : AEStronglyMeasurable (fun z : Cell d × Cell d => r z.2)
      ((torusVolume d).prod (torusVolume d)) :=
    hr.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine (integrable_prod_iff' (hk.pair.aestronglyMeasurable.mul hm)).mpr
    ⟨ae_of_all _ (fun y => (hk.right y).mul_const (r y)), ?_⟩
  refine (hr.norm.const_mul (∫ x, ‖k x‖ ∂torusVolume d)).congr (ae_of_all _ fun y => ?_)
  have h := integral_cell_shift (f := fun x => ‖k x‖)
    (fun b x => congrArg norm (hk.periodic b x)) (-y)
  simp only [Pi.mul_apply, norm_mul, integral_mul_const, sub_eq_add_neg, h]

theorem convolution_L1 (hk : KernelDensity κ i k) (hr : Integrable r (torusVolume d)) :
    Integrable (cellConvolution k r) (torusVolume d) :=
  (convolution_L1_pair hk hr).integral_prod_left

theorem convolution_L1_test (hk : KernelDensity κ i k) (hr : Integrable r (torusVolume d))
    (hψ : PeriodicTest ψ) :
    Integrable (fun z : Cell d × Cell d => k (z.1 - z.2) * r z.2 * ψ z.1)
      ((torusVolume d).prod (torusVolume d)) := by
  obtain ⟨C, hc⟩ := hψ.bounded
  exact (convolution_L1_pair hk hr).mul_of_top_left
    (memLp_top_of_bound (hψ.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      C (ae_of_all _ fun z => hc z.1))

theorem convolution_L1_inner (hk : KernelDensity κ i k) (hr : Integrable r (torusVolume d))
    (hψ : PeriodicTest ψ) :
    Integrable (fun y => (∫ x, k (x - y) * ψ x ∂torusVolume d) * r y)
      (torusVolume d) := by
  have hu := (convolution_L1_test hk hr hψ).integral_prod_right
  simp only [← integral_mul_const]
  refine hu.congr (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => ?_))
  exact mul_right_comm _ _ _

theorem convolution_L1_pairing (hk : KernelDensity κ i k) (hr : Integrable r (torusVolume d))
    (hψ : PeriodicTest ψ) :
    (∫ x, cellConvolution k r x * ψ x ∂torusVolume d) =
      ∫ y, (∫ x, k (x - y) * ψ x ∂torusVolume d) * r y ∂torusVolume d := by
  unfold cellConvolution
  simp only [← integral_mul_const]
  rw [integral_integral_swap (convolution_L1_test hk hr hψ)]
  simp only [mul_right_comm (k _)]

/-- The divergence identity transfers to L¹ vorticities. -/
theorem convolution_L1_divergence {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ}
    (hk : IntegrableKernel K D) (hr : Integrable r (torusVolume d)) (hψ : PeriodicTest ψ) :
    (∫ x, cellConvolution D r x * ψ x ∂torusVolume d) =
      -(∑ j, ∫ x, cellConvolution (K j) r x * cellPartial j ψ x ∂torusVolume d) := by
  have hi (j) (_ : j ∈ Finset.univ) :=
    convolution_L1_inner (hk.density j) hr (hψ.partial j)
  simp_rw [convolution_L1_pairing hk.divergence hr hψ,
    show ∀ j, (∫ x, cellConvolution (K j) r x * cellPartial j ψ x ∂torusVolume d) =
      ∫ y, (∫ x, K j (x - y) * cellPartial j ψ x ∂torusVolume d) * r y ∂torusVolume d from
        fun j => convolution_L1_pairing (hk.density j) hr (hψ.partial j),
    hk.shifted_parts hψ, neg_mul, Finset.sum_mul, integral_neg, integral_finset_sum _ hi]

theorem convolution_L1_mean (hk : KernelDensity κ i k) (hr : Integrable r (torusVolume d)) :
    (∫ x, cellConvolution k r x ∂torusVolume d) =
      (∫ x, k x ∂torusVolume d) * ∫ y, r y ∂torusVolume d := by
  have ht : PeriodicTest (fun _ : Cell d => (1 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  have he := convolution_L1_pairing hk hr ht
  simp only [hk.shift_test ht] at he
  simp only [mul_one, integral_const_mul] at he
  exact he

theorem convolution_L1_bound (hk : KernelDensity κ i k) (hr : Integrable r (torusVolume d)) :
    (∫ x, ‖cellConvolution k r x‖ ∂torusVolume d) ≤
      (∫ x, ‖k x‖ ∂torusVolume d) * ∫ y, ‖r y‖ ∂torusVolume d := by
  have hi := convolution_L1_pair hk hr
  refine (integral_mono (convolution_L1 hk hr).norm hi.norm.integral_prod_left
    (fun _ => norm_integral_le_integral_norm _)).trans_eq ?_
  rw [integral_integral_swap hi.norm]
  have he (y : Cell d) : (∫ x, ‖k (x - y)‖ ∂torusVolume d) = ∫ x, ‖k x‖ ∂torusVolume d :=
    by
      simpa only [sub_eq_add_neg] using integral_cell_shift (f := fun x => ‖k x‖)
        (fun b x => congrArg norm (hk.periodic b x)) (-y)
  simp only [norm_mul, integral_mul_const, he, integral_const_mul]

end Inviscid

end JabinWang
