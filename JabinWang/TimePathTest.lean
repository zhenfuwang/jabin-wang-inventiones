import JabinWang.TimePrimitive
import JabinWang.TorusMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Testing time primitives on the torus

A primitive identity almost everywhere in time along almost every
spatial path gives the weak time equation for arbitrary smooth
space-time tests vanishing at the terminal time. The initial trace
appears explicitly and need not be continuous in space.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

private theorem scalar_path_test {t : ℝ} {u v η : ℝ → ℝ} (ht : 0 ≤ t)
    (hu : IntervalIntegrable u volume 0 t) (hv : IntervalIntegrable v volume 0 t)
    (hp : ∀ᵐ s ∂volume.restrict (Icc 0 t), u s = u 0 + ∫ q in (0 : ℝ)..s, v q)
    (hη : ContDiff ℝ ∞ η) (hend : η t = 0) :
    (∫ s in Icc 0 t, u s * deriv η s) + u 0 * η 0 = -(∫ s in Icc 0 t, v s * η s) := by
  have hc := hη.continuous_deriv (by simp)
  have hi (q : ℝ) : IntervalIntegrable (deriv η) volume q t := hc.intervalIntegrable _ _
  have hd (q : ℝ) : (∫ s in q..t, deriv η s) = -η q := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hη.differentiable (by simp) x)
      (hi q), hend, zero_sub]
  have hs : (∫ s in (0 : ℝ)..t, u s * deriv η s - u 0 * deriv η s) =
      -(∫ s in (0 : ℝ)..t, v s * η s) := by
    refine Eq.trans ?_ ((integral_past_future ht hv (hi 0)).trans ?_)
    · apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
      filter_upwards [hp] with s hs
      rw [← sub_mul, hs, add_sub_cancel_left]
    · simp_rw [hd, mul_neg, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_sub (hu.mul_continuousOn hc.continuousOn)
    ((hi 0).const_mul (u 0)), intervalIntegral.integral_const_mul, hd, mul_neg,
    sub_neg_eq_add, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    restrict_Ioc_eq_restrict_Icc] at hs
  exact hs

private theorem integrable_mul_on_compact {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    {K : Set X} (hf : Integrable f μ) (hg : Continuous g) (hK : IsCompact K)
    (hs : ∀ᵐ x ∂μ, x ∈ K) : Integrable (fun x => f x * g x) μ := by
  obtain ⟨B, hb⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  simpa only [mul_comm] using hf.bdd_mul' hg.aestronglyMeasurable (hs.mono hb)

/-- Test the almost-everywhere time paths against a smooth space-time
function, with the initial term and a vanishing terminal test. -/
theorem timePath_test {d : ℕ} {t : ℝ} {r g : ℝ → Cell d → ℝ}
    (ht : 0 ≤ t) (hi : Integrable (r 0) (torusVolume d))
    (hr : Integrable (Function.uncurry r)
      ((volume.restrict (Icc 0 t)).prod (torusVolume d)))
    (hg : Integrable (Function.uncurry g)
      ((volume.restrict (Icc 0 t)).prod (torusVolume d)))
    (hp : ∀ᵐ x ∂torusVolume d, ∀ᵐ s ∂volume.restrict (Icc 0 t),
      r s x = r 0 x + ∫ q in (0 : ℝ)..s, g q x)
    {φ : ℝ × Cell d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hend : ∀ x, φ (t, x) = 0) :
    (∫ s in (0 : ℝ)..t, ∫ x, r s x * deriv (fun q => φ (q, x)) s ∂torusVolume d) +
      (∫ x, r 0 x * φ (0, x) ∂torusVolume d) =
      -(∫ s in (0 : ℝ)..t, ∫ x, g s x * φ (s, x) ∂torusVolume d) := by
  let K := Icc (0 : Cell d) 1
  let m := (volume : Measure ℝ).restrict (Icc 0 t)
  have hK : IsCompact K := isCompact_Icc
  have hcell : ∀ᵐ x ∂torusVolume d, x ∈ K := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      with x hx
    exact ⟨fun j => (hx j (mem_univ j)).1, fun j => (hx j (mem_univ j)).2.le⟩
  have hbox : ∀ᵐ z ∂m.prod (torusVolume d), z ∈ Icc 0 t ×ˢ K := by
    have hs : ∀ᵐ s ∂m, s ∈ Icc 0 t := ae_restrict_mem measurableSet_Icc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae hcell] with z h₁ h₂
    exact ⟨h₁, h₂⟩
  have hder : Continuous (fun z : ℝ × Cell d => deriv (fun s => φ (s, z.2)) z.1) := by
    have he (z : ℝ × Cell d) :
        deriv (fun s => φ (s, z.2)) z.1 = fderiv ℝ φ z (1, 0) := by
      have hline : HasDerivAt (fun s => (s, z.2)) ((1, 0) : ℝ × Cell d) z.1 :=
        (hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _)
      exact ((hφ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hline).deriv
    simp_rw [he]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hr' := integrable_mul_on_compact hr hder (isCompact_Icc.prod hK) hbox
  have hg' := integrable_mul_on_compact hg hφ.continuous (isCompact_Icc.prod hK) hbox
  have hi' := integrable_mul_on_compact (g := fun x => φ (0, x)) hi
    (hφ.continuous.comp (continuous_const.prodMk continuous_id)) hK hcell
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    restrict_Ioc_eq_restrict_Icc, integral_integral_swap hr',
    integral_integral_swap (f := fun s x => g s x * φ (s, x)) hg', ← integral_neg]
  refine (integral_add hr'.integral_prod_right hi').symm.trans ?_
  refine integral_congr_ae ?_
  filter_upwards [hp, hr.prod_left_ae, hg.prod_left_ae] with x hx hxr hxg
  exact scalar_path_test (u := fun s => r s x) (v := fun s => g s x)
    (η := fun s => φ (s, x)) ht ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hxr)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hxg) hx
    (hφ.comp (contDiff_id.prodMk contDiff_const)) (hend x)

end JabinWang
