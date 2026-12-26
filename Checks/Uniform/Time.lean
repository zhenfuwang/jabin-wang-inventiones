import JabinWang.TorusMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Time testing under the uniform configuration law

The spatial law is supported on the closed unit cube. This gives absolute
integrability for Fubini, so integration by parts in time can be performed
at each fixed configuration.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ContDiff

variable {N d : ℕ} {t : ℝ}

private theorem uniform_support :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin N => torusVolume d), x ∈ Icc (0 : Fin N → Cell d) 1 := by
  have hcell : ∀ᵐ x ∂torusVolume d, x ∈ Icc (0 : Cell d) 1 := by
    unfold torusVolume
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      with x hx
    exact ⟨fun j => (hx j (mem_univ j)).1, fun j => (hx j (mem_univ j)).2.le⟩
  have hall := ae_all_iff.mpr fun i : Fin N =>
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae hcell
  exact hall.mono fun _ hx => ⟨fun i => (hx i).1, fun i => (hx i).2⟩

private theorem uniform_swap (ht : 0 ≤ t) {f : ℝ × (Fin N → Cell d) → ℝ}
    (hf : Continuous f) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    (∫ s in (0 : ℝ)..t, ∫ x, f (s, x) ∂m) = ∫ x, (∫ s in (0 : ℝ)..t, f (s, x)) ∂m := by
  intro m
  let K := Icc (0 : ℝ) t ×ˢ Icc (0 : Fin N → Cell d) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hi : Integrable f ((volume.restrict (Icc 0 t)).prod m) := by
    have hs : ∀ᵐ s ∂volume.restrict (Icc 0 t), s ∈ Icc 0 t := ae_restrict_mem measurableSet_Icc
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae uniform_support] with z h₁ h₂
    exact hC z ⟨h₁, h₂⟩
  simp_rw [intervalIntegral.integral_of_le ht, restrict_Ioc_eq_restrict_Icc]
  exact integral_integral_swap (f := fun s x => f (s, x)) hi

/-- The moving value under the uniform law satisfies the weak time
identity, with its original initial trace. -/
theorem uniform_time (ht : 0 ≤ t)
    {φ : ℝ × (Fin N → Cell d) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (he : η t = 0) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    (∫ s in (0 : ℝ)..t, ((∫ x, φ (s, x) ∂m) - (∫ x, φ (0, x) ∂m)) * deriv η s) =
      -(∫ s in (0 : ℝ)..t, (∫ x, deriv (fun q => φ (q, x)) s ∂m) * η s) := by
  intro m
  have hi (s : ℝ) : Integrable (fun x => φ (s, x)) m := by
    have hc : Continuous (fun x => φ (s, x)) :=
      hφ.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin N → Cell d)) (b := 1))
      |>.exists_bound_of_continuousOn hc.continuousOn
    exact Integrable.of_bound hc.aestronglyMeasurable C (uniform_support.mono hC)
  have hd : Continuous (fun z : ℝ × (Fin N → Cell d) => deriv (fun s => φ (s, z.2)) z.1) := by
    have h (z : ℝ × (Fin N → Cell d)) :
        deriv (fun s => φ (s, z.2)) z.1 = fderiv ℝ φ z (1, 0) := by
      have hline : HasDerivAt (fun s => (s, z.2)) ((1, 0) : ℝ × (Fin N → Cell d)) z.1 :=
        (hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ _)
      exact ((hφ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1 hline).deriv
    simp_rw [h]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hL : Continuous (fun z => (φ z - φ (0, z.2)) * deriv η z.1) :=
    (hφ.continuous.sub (hφ.continuous.comp (continuous_const.prodMk continuous_snd))).mul
      ((hη.continuous_deriv (by simp)).comp continuous_fst)
  have hR : Continuous (fun z : ℝ × (Fin N → Cell d) =>
      deriv (fun s => φ (s, z.2)) z.1 * η z.1) := hd.mul (hη.continuous.comp continuous_fst)
  have hl (s : ℝ) : ((∫ x, φ (s, x) ∂m) - (∫ x, φ (0, x) ∂m)) * deriv η s =
      ∫ x, (φ (s, x) - φ (0, x)) * deriv η s ∂m := by
    rw [integral_mul_const, integral_sub (hi s) (hi 0)]
  simp_rw [hl, ← integral_mul_const]
  rw [uniform_swap ht hL, uniform_swap ht hR, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have hf : ContDiff ℝ ∞ (fun q => φ (q, x)) :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have hx := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := t) (u := fun q => φ (q, x) - φ (0, x)) (v := η)
    (u' := deriv (fun q => φ (q, x))) (v' := deriv η)
    (fun q _ => ((hf.differentiable (by simp) q).hasDerivAt.sub_const _))
    (fun q _ => (hη.differentiable (by simp) q).hasDerivAt)
    ((hf.continuous_deriv (by simp)).intervalIntegrable _ _)
    ((hη.continuous_deriv (by simp)).intervalIntegrable _ _)
  simpa only [he, mul_zero, sub_self, zero_mul, zero_sub] using hx

end JabinWang.Checks
