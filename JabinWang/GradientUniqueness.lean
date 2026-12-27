import JabinWang.FisherEndpoint
import JabinWang.DistributionGradient
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Uniqueness of the joint weak gradient on finite Fisher slabs

First separate signed integrable functions by smooth periodic tests.
Then apply this to each coordinate of the gradient and use Fubini to
recover equality on the entire space-time slab, including the vacuum.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ae_eq_of_signed_joint_tests {p q : (Fin N → Cell d) → ℝ}
    (hp : Integrable p (Measure.pi fun _ => torusVolume d))
    (hq : Integrable q (Measure.pi fun _ => torusVolume d))
    (he : ∀ φ, JointPeriodicTest φ →
      (∫ x, p x * φ x ∂Measure.pi fun _ => torusVolume d) =
        ∫ x, q x * φ x ∂Measure.pi fun _ => torusVolume d) :
    p =ᵐ[Measure.pi (fun _ => torusVolume d)] q := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  refine Integrable.ae_eq_of_forall_setIntegral_eq p q hp hq ?_
  intro S hS _
  let φ := S.indicator (fun _ => (1 : ℝ))
  have hφ : Measurable φ := measurable_const.indicator hS
  have hb (x) : |φ x| ≤ 1 := by by_cases hx : x ∈ S <;> simp [φ, hx]
  obtain ⟨ψ, hψ, ⟨C, hC⟩, hl⟩ := exists_jointPeriodicTest_seq hφ ⟨1, hb⟩
  have ht (f : (Fin N → Cell d) → ℝ) (hf : Integrable f m) :
      Tendsto (fun n => ∫ x, f x * ψ n x ∂m) atTop (𝓝 (∫ x in S, f x ∂m)) := by
    have hid : S.indicator f = fun x => f x * φ x := by
      funext x
      by_cases hx : x ∈ S <;> simp [φ, hx]
    rw [← integral_indicator hS, hid]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * C)
      (fun n => hf.aestronglyMeasurable.mul (hψ n).1.continuous.aestronglyMeasurable)
      (hf.norm.mul_const C) ?_ (hl.mono fun x hx => hx.const_mul _)
    intro n
    exact ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_eq_abs (ψ n x)]
      exact mul_le_mul_of_nonneg_left (hC n x) (norm_nonneg _)
  exact tendsto_nhds_unique_of_eventuallyEq (ht _ hp) (ht _ hq)
    (Eventually.of_forall fun n => he _ (hψ n))

private theorem ae_eq_on_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f g : X × Y → ℝ}
    (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (he : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x,y) = g (x,y)) : f =ᵐ[μ.prod ν] g := by
  have hi := (hf.sub hg).norm
  have hz : ∫ z, ‖(f - g) z‖ ∂μ.prod ν = 0 := by
    rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [he] with x hx
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hx] with y hy
    simp [hy]
  have ha := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _) hi).mp hz
  filter_upwards [ha] with z hz'
  exact sub_eq_zero.mp (norm_eq_zero.mp hz')

variable {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w v : Fin N → ℝ × (Fin N → Cell d) → E} {t : ℝ}

theorem DistributionGradient.unique (e : OrthonormalBasis (Fin d) ℝ E)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hn : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hw : DistributionGradient ρ w e t) (hv : DistributionGradient ρ v e t)
    (hf : FisherData ρ w t) (hg : FisherData ρ v t) (i : Fin N) :
    w i =ᵐ[(volume.restrict (Ioc 0 t)).prod (Measure.pi fun _ => torusVolume d)] v i := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let μ := (volume.restrict (Ioc 0 t)).prod m
  have hi := integrable_configuration_density hm hp hn
  have hs := hw.slices hm hp hn e.orthonormal
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ha => hf.restrict ha.2)
  have hs' := hv.slices hm hp hn e.orthonormal
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ha => hg.restrict ha.2)
  rw [← restrict_Ioc_eq_restrict_Icc] at hs hs'
  have he (j : Fin d) : ∀ᵐ z ∂μ, ⟪w i z, e j⟫ = ⟪v i z, e j⟫ := by
    have hx := hf.integrable_inner hp e.orthonormal hi i j
    have hy := hg.integrable_inner hp e.orthonormal hi i j
    refine ae_eq_on_product hx hy ?_
    filter_upwards [hs, hs', hx.prod_right_ae, hy.prod_right_ae] with s hw' hv' hix hiy
    refine ae_eq_of_signed_joint_tests hix hiy fun φ hφ => ?_
    exact neg_injective ((hw' i j φ hφ).symm.trans (hv' i j φ hφ))
  filter_upwards [ae_all_iff.mpr he] with z hz
  calc
    w i z = ∑ j, ⟪e j, w i z⟫ • e j := (e.sum_repr' (w i z)).symm
    _ = ∑ j, ⟪e j, v i z⟫ • e j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm, hz j, real_inner_comm]
    _ = v i z := e.sum_repr' (v i z)

end JabinWang
