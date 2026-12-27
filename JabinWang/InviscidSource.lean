import JabinWang.InviscidTransport
import JabinWang.InviscidHeatBalance

/-!
# A linear bound for the transport source

The convolution is controlled by the cell L¹ norm of the kernel.
For the external field we use its integrability from the divergence
identity and retain linear growth in the velocity at each position.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {p : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ} {B c C : ℝ}

theorem moving_convolution_measurable {k : Cell d → ℝ} (hk : Measurable k)
    (hp : Measurable p) :
    Measurable (fun z : ℝ × Cell d => cellConvolution k (fun y => p (z.1,y)) z.2) := by
  have hm : Measurable (fun z : (ℝ × Cell d) × Cell d =>
      k (z.1.2 - z.2) * p (z.1.1, z.2)) := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem source_measurable (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hr : RegularDensity p g c B C) : Measurable (transportSource e F f K D p g) := by
  have hv (j) : Measurable (fun z : ℝ × Cell d => flowVelocity e F K p z.1 j z.2) :=
    ((hF.measurable.inner stronglyMeasurable_const).measurable.comp measurable_snd).add
      (moving_convolution_measurable (hk.measurable j) hr.continuous.measurable)
  have hd : Measurable (fun z : ℝ × Cell d => flowDivergence f D p z.1 z.2) :=
    (hF.div_measurable.comp measurable_snd).add
      (moving_convolution_measurable hk.divergence.measurable hr.continuous.measurable)
  exact ((Finset.measurable_sum _ fun j _ => (hv j).mul (hr.measurable j)).add
    (hr.continuous.measurable.mul hd)).neg

theorem source_bound (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    (hk : IntegrableKernel K D) (hr : RegularDensity p g c B C) :
    ∃ R : ℝ, ∀ᵐ z ∂cellTimeVolume d, ‖transportSource e F f K D p g z‖ ≤
      R * (1 + ‖F z.2‖) := by
  let L := fun k : Cell d → ℝ => (∫ y, ‖k y‖ ∂torusVolume d) * B
  have hB := (norm_nonneg _).trans (hr.bounded 0)
  have hn (k) : 0 ≤ L k := mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) hB
  refine ⟨(∑ j, (1 + L (K j)) * |C|) + B * (divergenceSize f + L D), ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hF.distributional.div_bound] with z hz
  have hf := norm_nonneg (F z.2)
  have h1 : 1 ≤ 1 + ‖F z.2‖ := le_add_of_nonneg_right hf
  have hb (x) := hr.bounded (z.1, x)
  unfold transportSource
  rw [norm_neg, add_mul, sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (sum_le_sum fun j _ => ?_)) ?_)
  · rw [norm_mul, mul_right_comm (1 + L _)]
    refine mul_le_mul ?_ ((hr.grad_bound j z).trans (le_abs_self _)) (norm_nonneg _)
      (mul_nonneg (add_nonneg zero_le_one (hn _)) (zero_le_one.trans h1))
    have hh := norm_inner_le_norm (𝕜 := ℝ) (F z.2) (e j)
    rw [he.norm_eq_one, mul_one] at hh
    refine (norm_add_le _ _).trans ((add_le_add hh (convolution_bound (hk.density j) hb _)).trans ?_)
    rw [add_mul, one_mul]
    exact add_le_add (le_add_of_nonneg_left zero_le_one) (le_mul_of_one_le_right (hn _) h1)
  · rw [norm_mul]
    have hd : 0 ≤ divergenceSize f := ENNReal.toReal_nonneg
    refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg hB (add_nonneg hd (hn D))) h1)
    exact mul_le_mul (hr.bounded z) ((norm_add_le _ _).trans
      (add_le_add hz (convolution_bound hk.divergence hb _))) (norm_nonneg _) hB

theorem local_snd {u : Cell d → ℝ} (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (fun z : ℝ × Cell d => u z.2) (cellTimeVolume d) := by
  refine locallyIntegrable_iff.mpr fun S hS => ?_
  let U := Prod.fst '' S
  have hU : IsCompact U := hS.image continuous_fst
  letI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  refine IntegrableOn.mono_set (s := S) (t := U ×ˢ (Prod.snd '' S)) ?_
    (fun z hz => ⟨mem_image_of_mem Prod.fst hz, mem_image_of_mem Prod.snd hz⟩)
  rw [IntegrableOn, cellTimeVolume, ← Measure.prod_restrict]
  exact Integrable.comp_snd (hu.integrableOn_isCompact (hS.image continuous_snd)) _

theorem transport_control (e : OrthonormalBasis (Fin d) ℝ E)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hr : RegularDensity p g c B C) : ∃ R, SourceControl F (transportSource e F f K D p g) R := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hi := hF.distributional.externalField.locallyIntegrable_norm hF.distributional.tests hn
  obtain ⟨R, hb⟩ := source_bound e.orthonormal hF hk hr
  have hm := source_measurable hF hk hr
  refine ⟨R, hm, ?_, hb⟩
  have hu := (locallyIntegrable_const (1 : ℝ) (μ := cellTimeVolume d)).add (local_snd hi)
  exact (hu.smul R).mono hm.aestronglyMeasurable (hb.mono fun z hz => hz.trans
    (le_abs_self _))

end JabinWang.Inviscid
