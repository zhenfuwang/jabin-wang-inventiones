import JabinWang.InviscidSobolev
import JabinWang.ConvolutionStability

/-!
# Integrable fluxes before selecting a continuous representative

The reference density can be changed on arbitrary spacetime null
sets. Its essential spatial bound controls all translates in the
ordinary convolution with the kernel.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped RealInnerProductSpace ENNReal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℝ → Cell d → ℝ} {e : Fin d → E} {F : Cell d → E} {f D k ψ : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {t c B C : ℝ}

namespace W1Reference

theorem convolution (h : W1Reference r t c B C) (hm : Measurable k)
    (hi : Integrable k (torusVolume d)) :
    MemLp (fun z : ℝ × Cell d => ∫ y, k y * r z.1 (z.2 - y) ∂torusVolume d)
      ∞ (cellSlab d t) := by
  have hv : Measurable (fun z : (ℝ × Cell d) × Cell d => (z.1.1, z.1.2 - z.2)) := by
    fun_prop
  have hmeas : StronglyMeasurable (fun z : ℝ × Cell d =>
      ∫ y, k y * r z.1 (z.2 - y) ∂torusVolume d) := ((hm.comp measurable_snd).mul
    (h.measurable.comp hv)).stronglyMeasurable.integral_prod_right'
  refine memLp_top_of_bound hmeas.aestronglyMeasurable
    ((∫ y, ‖k y‖ ∂torusVolume d) * B) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.spatial] with z hz
  have ha : ∀ᵐ y ∂torusVolume d, |r z.1 (z.2 - y)| ≤ B :=
    ae_restrict_of_ae ((Measure.measurePreserving_sub_left volume z.2).quasiMeasurePreserving.ae
      hz.cover)
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const B) ?_).trans_eq (integral_mul_const ..)
  filter_upwards [ha] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

theorem velocity (h : W1Reference r t c B C) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D) (j : Fin d) :
    Integrable (fun z : ℝ × Cell d => functionVelocity K F r e z.1 j z.2) (cellSlab d t) := by
  simp_rw [functionVelocity_coordinate he]
  exact ((hF.distributional.tests.integrable_inner measurable_id j).comp_snd
    (volume.restrict (Icc 0 t))).add
      ((h.convolution (hk.measurable j) (hk.integrable j)).integrable le_top)

theorem test_top (hψ : PeriodicTest ψ) (t : ℝ) :
    MemLp (fun z : ℝ × Cell d => ψ z.2) ∞ (cellSlab d t) := by
  obtain ⟨A, ha⟩ := hψ.bounded
  exact memLp_top_of_bound (hψ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable A
    (ae_of_all _ fun z => ha z.2)

theorem flux (h : W1Reference r t c B C) (ht : 0 ≤ t) (he : Orthonormal ℝ e)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D) (hψ : PeriodicTest ψ)
    (σ : ℝ) : IntervalIntegrable (fluxObservation K F r e σ ψ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  unfold IntegrableOn fluxObservation cellFluxAction
  refine integrable_finset_sum univ fun j _ => ?_
  have hi := ((h.velocity he hF hk j).mul_of_top_right h.cell_top).mul_of_top_left
    (test_top (hψ.partial j) t)
  have hu := (h.cell_top.integrable le_top).mul_of_top_left (test_top ((hψ.partial j).partial j) t)
  exact hi.integral_prod_left.add (hu.integral_prod_left.const_mul σ)

end W1Reference
end JabinWang.Inviscid
