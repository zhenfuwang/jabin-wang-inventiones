import JabinWang.MultiIndex
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Moment expansion under the product law

In Section 4 of Jabin and Wang, fix one particle `a` and expand a power of
its interaction sum. Each word selects one summand from each factor.
-/

namespace JabinWang

open Finset MeasureTheory

variable {X : Type*} {N p : ℕ}

/-- A product indexed by a word of length `p`, with the first particle fixed. -/
noncomputable def wordProduct (ψ : X → X → ℝ) (a : Fin N) (I : MultiIndex N p)
    (x : Fin N → X) : ℝ :=
  ∏ j, ψ (x a) (x (I j))

/-- The expansion is pointwise and does not require centering or independence. -/
theorem sum_pow_eq_sum_wordProduct (ψ : X → X → ℝ) (a : Fin N) (p : ℕ) (x : Fin N → X) :
    (∑ i, ψ (x a) (x i)) ^ p = ∑ I : MultiIndex N p, wordProduct ψ a I x :=
  Finset.sum_pow' univ (fun i => ψ (x a) (x i)) p

variable {ψ : X → X → ℝ} {B : ℝ}

theorem abs_wordProduct_le (hb : ∀ x y, |ψ x y| ≤ B)
    (a : Fin N) (I : MultiIndex N p) (x : Fin N → X) :
    |wordProduct ψ a I x| ≤ B ^ p := by
  rw [wordProduct, Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Fin p, B := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => hb _ _)
    _ = _ := by simp

variable [MeasurableSpace X]

theorem measurable_wordProduct (hψ : Measurable (Function.uncurry ψ))
    (a : Fin N) (I : MultiIndex N p) : Measurable (wordProduct ψ a I) := by
  refine Finset.measurable_prod (f := fun j (x : Fin N → X) => ψ (x a) (x (I j)))
    univ fun j _ => ?_
  have h (i : Fin N) : Measurable (fun x : Fin N → X => x i) := measurable_pi_apply i
  exact hψ.comp ((h a).prodMk (h (I j)))

variable (μ : Measure X)

private theorem ae_norm_wordProduct_le (hB : 0 ≤ B) (hb : ∀ x y, |ψ x y| ≤ B)
    (a : Fin N) (I : MultiIndex N p) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin N => μ)), ‖wordProduct ψ a I x‖ ≤ ‖B ^ p‖ := by
  refine Filter.Eventually.of_forall fun x => ?_
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hB p)] using abs_wordProduct_le hb a I x

variable [IsProbabilityMeasure μ]

theorem integrable_wordProduct (hψ : Measurable (Function.uncurry ψ))
    (hB : 0 ≤ B) (hb : ∀ x y, |ψ x y| ≤ B) (a : Fin N) (I : MultiIndex N p) :
    Integrable (wordProduct ψ a I) (Measure.pi (fun _ : Fin N => μ)) := by
  exact (integrable_const (B ^ p)).mono (measurable_wordProduct hψ a I).aestronglyMeasurable
    (ae_norm_wordProduct_le μ hB hb a I)

theorem abs_integral_wordProduct_le (hB : 0 ≤ B) (hb : ∀ x y, |ψ x y| ≤ B)
    (a : Fin N) (I : MultiIndex N p) :
    |∫ x, wordProduct ψ a I x ∂(Measure.pi (fun _ : Fin N => μ))| ≤ B ^ p := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hB p), measureReal_univ_eq_one, mul_one]
    using norm_integral_le_of_norm_le_const (ae_norm_wordProduct_le μ hB hb a I)

theorem integrable_sum_pow (hψ : Measurable (Function.uncurry ψ))
    (hB : 0 ≤ B) (hb : ∀ x y, |ψ x y| ≤ B) (a : Fin N) (p : ℕ) :
    Integrable (fun x : Fin N → X => (∑ i, ψ (x a) (x i)) ^ p)
      (Measure.pi (fun _ : Fin N => μ)) := by
  simp_rw [sum_pow_eq_sum_wordProduct]
  exact integrable_finset_sum univ (fun I _ => integrable_wordProduct μ hψ hB hb a I)

/-- Expand the moment into finitely many integrals before applying the cancellation argument. -/
theorem integral_sum_pow_eq (hψ : Measurable (Function.uncurry ψ))
    (hB : 0 ≤ B) (hb : ∀ x y, |ψ x y| ≤ B) (a : Fin N) (p : ℕ) :
    (∫ x : Fin N → X, (∑ i, ψ (x a) (x i)) ^ p ∂(Measure.pi (fun _ : Fin N => μ))) =
      ∑ I : MultiIndex N p, ∫ x, wordProduct ψ a I x ∂(Measure.pi (fun _ : Fin N => μ)) := by
  simp_rw [sum_pow_eq_sum_wordProduct]
  exact integral_finset_sum univ (fun I _ => integrable_wordProduct μ hψ hB hb a I)

end JabinWang
