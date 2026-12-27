import JabinWang.DelortParts

/-!
# Divergence of the velocity convolved with a bounded density

Spatial tests can be translated before applying the distributional
identity for the kernel. Fubini then gives the same identity for its
convolution with the density.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset
open scoped ENNReal

variable {d : ℕ} {ι : Type*} {κ : CellAction d ι} {i : ι} {k r ψ D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {B : ℝ}

noncomputable def cellConvolution (k r : Cell d → ℝ) (x : Cell d) :=
  ∫ y, k (x - y) * r y ∂torusVolume d

theorem convolution_flip (hk : KernelDensity κ i k)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic r (fun j => (b j : ℝ))) (x : Cell d) :
    cellConvolution k r x = ∫ y, k y * r (x - y) ∂torusVolume d := by
  have hper (b : Fin d → ℤ) :
      Function.Periodic (fun y => k (x - y) * r y) (fun j => (b j : ℝ)) := by
    intro y
    simp only [← sub_sub, (hk.periodic b).sub_eq, hp b y]
  simpa only [sub_sub_cancel, cellConvolution] using (integral_cell_sub hper x).symm

theorem convolution_bound (hk : KernelDensity κ i k)
    (hb : ∀ x, ‖r x‖ ≤ B) (x : Cell d) :
    ‖cellConvolution k r x‖ ≤ (∫ y, ‖k y‖ ∂torusVolume d) * B := by
  have he := integral_cell_sub (f := fun y => ‖k y‖) (fun b y => congrArg norm (hk.periodic b y)) x
  refine (norm_integral_le_of_norm_le (((hk.left x).norm).mul_const B) ?_).trans_eq ?_
  · exact ae_of_all _ fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · rw [integral_mul_const, he]

theorem convolution_pair_integrable (hk : KernelDensity κ i k) (hm : Measurable r)
    (hb : ∀ x, ‖r x‖ ≤ B) (hψ : PeriodicTest ψ) :
    Integrable (fun z : Cell d × Cell d => k (z.1 - z.2) * r z.2 * ψ z.1)
      ((torusVolume d).prod (torusVolume d)) := by
  obtain ⟨A, ha⟩ := hψ.bounded
  exact (hk.pair.mul_of_top_left (memLp_top_of_bound
    (hm.comp measurable_snd).aestronglyMeasurable B (ae_of_all _ fun z => hb z.2))).mul_of_top_left
    (memLp_top_of_bound (hψ.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      A (ae_of_all _ fun z => ha z.1))

theorem convolution_pairing (hk : KernelDensity κ i k) (hm : Measurable r)
    (hb : ∀ x, ‖r x‖ ≤ B) (hψ : PeriodicTest ψ) :
    (∫ x, cellConvolution k r x * ψ x ∂torusVolume d) =
      ∫ y, (∫ x, k (x - y) * ψ x ∂torusVolume d) * r y ∂torusVolume d := by
  have hi := convolution_pair_integrable hk hm hb hψ
  unfold cellConvolution
  simp only [← integral_mul_const]
  rw [integral_integral_swap hi]
  simp only [mul_right_comm (k _)]

theorem convolution_integrable (hk : KernelDensity κ i k) (hm : Measurable r)
    (hb : ∀ x, ‖r x‖ ≤ B) : Integrable (cellConvolution k r) (torusVolume d) :=
  (hk.pair.mul_of_top_left (memLp_top_of_bound
    (hm.comp measurable_snd).aestronglyMeasurable B
      (ae_of_all _ fun z => hb z.2))).integral_prod_left

theorem convolution_divergence (hk : IntegrableKernel K D) (hm : Measurable r)
    (hb : ∀ x, ‖r x‖ ≤ B) (hψ : PeriodicTest ψ) :
    (∫ x, cellConvolution D r x * ψ x ∂torusVolume d) =
      -(∑ j, ∫ x, cellConvolution (K j) r x * cellPartial j ψ x ∂torusVolume d) := by
  have hi (j) (_ : j ∈ Finset.univ) :
      Integrable (fun y => (∫ x, K j (x - y) * cellPartial j ψ x ∂torusVolume d) * r y)
        (torusVolume d) := by
    have hu := (convolution_pair_integrable (hk.density j) hm hb (hψ.partial j)).integral_prod_right
    simp only [← integral_mul_const]
    refine hu.congr (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => ?_))
    exact mul_right_comm _ _ _
  simp_rw [convolution_pairing hk.divergence hm hb hψ,
    show ∀ j, (∫ x, cellConvolution (K j) r x * cellPartial j ψ x ∂torusVolume d) =
      ∫ y, (∫ x, K j (x - y) * cellPartial j ψ x ∂torusVolume d) * r y ∂torusVolume d from
        fun j => convolution_pairing (hk.density j) hm hb (hψ.partial j),
    hk.shifted_parts hψ, neg_mul, sum_mul, integral_neg, integral_finset_sum _ hi]

end JabinWang.Inviscid
