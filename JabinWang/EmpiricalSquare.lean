import JabinWang.EmpiricalTest
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Square integrability of a sample mean forces a finite one-particle second moment
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} {g : X → ℝ} {b c : ℝ} {p : (Fin N → X) → ℝ}

/-- Freeze all but one observation. The remaining affine map has
nonzero slope, so a finite second moment would imply one for g. -/
theorem memLp_of_sample_square (hN : 0 < N) (hg : Measurable g)
    (hi : Integrable (fun x : Fin N → X => ((∑ j, g (x j)) / N - b) ^ 2)
      (Measure.pi fun _ => μ)) : MemLp g 2 μ := by
  cases N with
  | zero => exact (lt_irrefl _ hN).elim
  | succ n =>
    let i : Fin (n + 1) := 0
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => X) i).symm
    let m := Measure.pi fun _ : Fin n => μ
    have he := (measurePreserving_piFinSuccAbove (fun _ => μ) i).symm
    have hj : Integrable (fun z => ((∑ j, g (e z j)) / (↑(n + 1 : ℕ) : ℝ) - b) ^ 2)
        (μ.prod m) := he.integrable_comp_of_integrable hi
    obtain ⟨y,hy⟩ := hj.prod_left_ae.exists
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
      Fin.sum_univ_succAbove _ i,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at hy
    let A := ∑ j, g (y j)
    let D := (↑(n + 1 : ℕ) : ℝ)
    have hd : D ≠ 0 := by unfold D; positivity
    have hm : Measurable (fun z => (g z + A) / D - b) := by fun_prop
    have hx := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hy
    apply (((hx.add (memLp_const b)).const_mul D).sub (memLp_const A)).ae_eq
    exact ae_of_all _ fun z => by simp only [Pi.sub_apply, Pi.add_apply, sub_add_cancel,
      mul_div_cancel₀ _ hd, add_sub_cancel_right]

/-- The extended mean squared error remains meaningful when the real
integral would be undefined. The lower bound may depend on N. -/
theorem empirical_square_top (hN : 0 < N) (hg : Measurable g) (h : ¬ MemLp g 2 μ)
    (hc : 0 < c) (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), c ≤ p x) (b : ℝ) :
    (∫⁻ x, ENNReal.ofReal (p x * ((∑ j, g (x j)) / N - b) ^ 2)
      ∂Measure.pi fun _ => μ) = ∞ := by
  by_contra hf
  let f (x : Fin N → X) := ((∑ j, g (x j)) / N - b) ^ 2
  have hm : Measurable f := by
    have hs := Finset.measurable_fun_sum Finset.univ
      (fun j _ => hg.comp (measurable_pi_apply (X := fun _ : Fin N => X) j))
    exact ((hs.div_const _).sub_const _).pow_const _
  have hi : Integrable (fun x => c * f x) (Measure.pi fun _ => μ) := by
    refine ⟨(hm.const_mul _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => mul_nonneg hc.le (sq_nonneg _))).mpr
        (lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr hf))⟩
    filter_upwards [hp] with x hx
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  apply h
  apply memLp_of_sample_square hN hg (b := b)
  exact (hi.const_mul c⁻¹).congr (ae_of_all _ fun x => inv_mul_cancel_left₀ hc.ne' (f x))

end JabinWang
