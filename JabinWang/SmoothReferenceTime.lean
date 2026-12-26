import JabinWang.SmoothReference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Classical time derivatives and the distributional trace

The time test vanishes only at its right endpoint. Integrating first
in time on each spatial fiber recovers exactly the initial term in the
weak equation.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {r : ℝ → Cell d → ℝ} {t c : ℝ}

theorem continuous_cell_time_integrable {g : ℝ × Cell d → ℝ}
    (hg : Continuous g) (ht : 0 ≤ t) :
    Integrable g ((volume.restrict (uIoc 0 t)).prod (torusVolume d)) := by
  rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
  obtain ⟨C, hC⟩ := continuous_cell_bound hg t
  exact Integrable.of_bound hg.aestronglyMeasurable C
    ((Measure.ae_prod_iff_ae_ae (measurableSet_le hg.norm.measurable measurable_const)).mpr hC)

theorem continuous_time_deriv (h : ContDiff ℝ ∞ (Function.uncurry r)) :
    Continuous (fun z : ℝ × Cell d => deriv (fun s => r s z.2) z.1) := by
  have he (z : ℝ × Cell d) :
      deriv (fun s => r s z.2) z.1 = fderiv ℝ (Function.uncurry r) z (1, 0) := by
    obtain ⟨s, x⟩ := z
    have ha := (h.differentiable (by simp) (s, x)).hasFDerivAt
    have hd : HasFDerivAt (fun q => r q x)
        ((fderiv ℝ (Function.uncurry r) (s, x)).comp (ContinuousLinearMap.inl ℝ ℝ (Cell d))) s :=
      HasFDerivAt.comp (𝕜 := ℝ) (f := fun q : ℝ => (q, x)) (g := Function.uncurry r) s
        ha (hasFDerivAt_prodMk_left s x)
    change deriv (fun q => r q x) s = _
    rw [deriv, hd.fderiv]
    rfl
  simp_rw [he]
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

theorem SmoothReference.time_equation (h : SmoothReference r t c) (ht : 0 ≤ t)
    {g : ℝ → Cell d → ℝ}
    (he : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d,
      deriv (fun u => r u x) s = g s x) :
    TorusTimeEquation r g t := by
  intro ψ hψ η hη hend
  let u := fun s x => (r s x - r 0 x) * ψ x
  let du := fun s x => deriv (fun q => r q x) s * ψ x
  have hu : Continuous (Function.uncurry u) :=
    (h.smooth.continuous.sub ((h.slice 0).1.continuous.comp continuous_snd)).mul
      (hψ.1.continuous.comp continuous_snd)
  have hd : Continuous (Function.uncurry du) :=
    (continuous_time_deriv h.smooth).mul (hψ.1.continuous.comp continuous_snd)
  have hdη := hη.continuous_deriv (by simp)
  have hw (x : Cell d) : (∫ s in (0 : ℝ)..t, u s x * deriv η s) =
      -(∫ s in (0 : ℝ)..t, du s x * η s) := by
    have ht' (s : ℝ) : HasDerivAt (fun w => u w x) (du s x) s := by
      have hs : ContDiff ℝ ∞ (fun q => r q x) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
      exact (((hs.differentiable (by simp) s).hasDerivAt).sub_const _).mul_const _
    have hu' : Continuous (fun s => u s x) := hu.comp (continuous_id.prodMk continuous_const)
    have hd' : Continuous (fun s => du s x) := hd.comp (continuous_id.prodMk continuous_const)
    have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := t) hu'.continuousOn hη.continuous.continuousOn (fun _ _ => ht' _)
      (fun s _ => (hη.differentiable (by simp) s).hasDerivAt)
      (hd'.intervalIntegrable _ _) (hdη.intervalIntegrable _ _)
    simpa only [hend, show u 0 x = 0 by simp [u], mul_zero, zero_mul, sub_zero, zero_sub] using hh
  have hs (s) : ((∫ x, r s x * ψ x ∂torusVolume d) - (∫ x, r 0 x * ψ x ∂torusVolume d)) *
      deriv η s = ∫ x, u s x * deriv η s ∂torusVolume d := by
    rw [integral_mul_const, ← integral_sub (hψ.integrable_mul_right (h.slice s).integrable)
      (hψ.integrable_mul_right (h.slice 0).integrable)]
    simp only [u, sub_mul]
  have h₁ := intervalIntegral_integral_swap (f := fun s x => u s x * deriv η s)
    (continuous_cell_time_integrable (hu.mul (hdη.comp continuous_fst)) ht)
  have h₂ := intervalIntegral_integral_swap (f := fun s x => du s x * η s)
    (continuous_cell_time_integrable (hd.mul (hη.continuous.comp continuous_fst)) ht)
  simp_rw [hs]
  rw [h₁]
  simp_rw [hw]
  rw [integral_neg, ← h₂]
  apply congrArg Neg.neg
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
  filter_upwards [he] with s hse
  rw [integral_mul_const]
  exact congrArg (· * η s) (integral_congr_ae (hse.mono fun _ hx => congrArg (· * _) hx))

end JabinWang
