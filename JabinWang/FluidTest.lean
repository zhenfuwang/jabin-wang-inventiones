import JabinWang.FluidEquivalence
import JabinWang.SignedVorticity
import JabinWang.DistributionGradient

/-!
# Testing a smooth periodic residual on the closed time interval
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

variable {T : ℝ} {φ : Scalar}

theorem Smooth.signed_data (hf : Smooth f) (T : ℝ) : SignedData (Function.curry f) T := by
  obtain ⟨A,hA,hs⟩ := SmoothReference.sobolev_of_slices (r := Function.curry f)
    T hf.1 hf.slice
  exact ⟨hf.1.continuous.measurable, (hf.slice 0).2, (hf.slice 0).integrable,
    fun p _ => ⟨A,hA,hs.mono fun _ h => h _⟩⟩

theorem Smooth.time_pair (hf : Smooth f) (hT : 0 ≤ T) (hφ : Smooth φ)
    (ht : CompactTime T φ) : timePair (Function.curry f) T φ =
      -(∫ s in (0 : ℝ)..T, ∫ x, dt f (s,x) * φ (s,x) ∂torusVolume 2) := by
  have hi {g : Scalar} (hg : Smooth g) :
      Integrable g ((volume.restrict (Icc 0 T)).prod (torusVolume 2)) := by
    have h := continuous_cell_time_integrable hg.1.continuous hT
    rwa [uIoc_of_le hT, restrict_Ioc_eq_restrict_Icc] at h
  refine timePath_test (r := Function.curry f) (g := Function.curry (dt f))
    hT (hf.slice 0).integrable (hi hf) (hi (hf.derivative _)) ?_ hφ.1 ht.terminal
  refine ae_of_all _ fun x => ae_of_all _ fun q => ?_
  have hc : Continuous (fun s => dt f (s,x)) :=
    (hf.derivative (1,0)).1.continuous.comp (continuous_id.prodMk continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := q) (fun s _ => hf.time s x) (hc.intervalIntegrable _ _)
  simp only [Function.curry_apply, he, add_sub_cancel]

/-- A smooth periodic scalar field which vanishes as a distribution
on the open time interval also vanishes pointwise at the endpoints. -/
theorem Smooth.zero_of_test (hf : Smooth f) (hT : 0 < T)
    (h : ∀ ψ, Smooth ψ → CompactTime T ψ →
      (∫ s in (0 : ℝ)..T, ∫ x, f (s,x) * ψ (s,x) ∂torusVolume 2) = 0) :
    ∀ t ∈ Icc 0 T, ∀ x, f (t,x) = 0 := by
  have hc : Continuous (mean (f * f)) :=
    continuous_iff_continuousAt.mpr fun s => ((hf.mul hf).mean_hasDerivAt s).continuousAt
  have ha : ∀ᵐ s ∂volume.restrict (Icc 0 T), mean (f * f) s = 0 := by
    apply ae_zero_of_prefix_tests
    · exact ae_of_all _ fun s => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    intro η hη he hs
    let ψ := fun z : Point => f z * η z.1
    have hψ : Smooth ψ := by
      refine ⟨hf.1.mul (hη.comp contDiff_fst), fun b z => ?_⟩
      simp only [ψ, hf.2 b z, Prod.fst_add, add_zero]
    have ht : CompactTime T ψ := by
      refine ⟨tsupport η, he, hs.trans Ioo_subset_Iio_self, fun s hq x => ?_⟩
      simp [ψ, image_eq_zero_of_notMem_tsupport hq]
    have hp := h ψ hψ ht
    rw [intervalIntegral.integral_of_le hT.le] at hp
    simp only [ψ, ← mul_assoc, integral_mul_const] at hp
    simpa only [mean, Pi.mul_apply, mul_comm (η _)] using hp
  have he := Measure.eqOn_Icc_of_ae_eq volume hT.ne (g := fun _ => (0 : ℝ)) ha
    hc.continuousOn continuousOn_const
  intro s hs
  have hi : (∫ x, f (s,x) * f (s,x) ∂torusVolume 2) = 0 := he hs
  have hz : ∀ᵐ x ∂torusVolume 2, f (s,x) = 0 := by
    have hsq := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f (s,x)))
      ((hf.mul hf).slice s).integrable).mp hi
    filter_upwards [hsq] with x hx
    exact mul_self_eq_zero.mp hx
  have ha' : ∀ᵐ x ∂volume, f (s,x) = 0 :=
    periodic_ae_of_cell (p := fun v => v = 0) (hf.slice s).2 hz
  exact fun x => congrFun (Measure.eq_of_ae_eq ha' (hf.slice s).1.continuous
    (continuous_const (y := (0 : ℝ)))) x

end

end Fluid

end JabinWang
