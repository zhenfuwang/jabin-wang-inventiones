import JabinWang.RandomLabelMoment
import JabinWang.Coordinates

/-!
# Exact one-site expectations under a randomly placed bias
-/

namespace JabinWang

open MeasureTheory Finset Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N : ℕ} {u f : X → ℝ}

local notation "ν" => Measure.pi (fun _ : Fin N => μ)

theorem two_labels (hu : Measurable u) (hi : Integrable u μ)
    (hf : Measurable f) (hg : Integrable f μ) (hm : Integrable (fun y => u y * f y) μ)
    (i j : Fin N) :
    Integrable (fun x => u (x j) * f (x i)) ν ∧
    (∫ x, u (x j) * f (x i) ∂ν) =
      if j = i then ∫ y, u y * f y ∂μ else (∫ y, u y ∂μ) * (∫ y, f y ∂μ) := by
  by_cases he : j = i
  · subst j
    rw [if_pos rfl]
    have hp := measurePreserving_eval (fun _ : Fin N => μ) i
    exact ⟨hp.integrable_comp_of_integrable hm,integral_preserving hp (hu.mul hf)⟩
  rw [if_neg he]
  have hp := measurePreserving_pair μ (Ne.symm he)
  exact ⟨hp.integrable_comp_of_integrable (hi.mul_prod hg),
    (integral_preserving hp ((hu.comp measurable_fst).mul (hf.comp measurable_snd))).trans
      (integral_prod_mul u f)⟩

/-- The diagonal contribution is diluted by exactly one over the
population, even when the observable is unbounded. -/
theorem randomLabel_pairing (hu : Measurable u) (hi : Integrable u μ)
    (hf : Measurable f) (hg : Integrable f μ) (hm : Integrable (fun y => u y * f y) μ)
    (i : Fin N) :
    Integrable (fun x => randomLabel N u x * f (x i)) ν ∧
    (∫ x, randomLabel N u x * f (x i) ∂ν) =
      ((∫ y, u y * f y ∂μ) + (N - 1 : ℝ) * ((∫ y, u y ∂μ) * (∫ y, f y ∂μ))) / N := by
  have hh := two_labels hu hi hf hg hm i
  have hv (j : Fin N) (_ : j ∈ univ) := (hh j).1
  simp only [randomLabel,div_mul_eq_mul_div,Finset.sum_mul]
  refine ⟨(integrable_finset_sum _ hv).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ hv]
  simp_rw [fun j => (hh j).2]
  let A := ∫ y, u y * f y ∂μ
  let B := (∫ y, u y ∂μ) * (∫ y, f y ∂μ)
  have he (j : Fin N) : (if j = i then A else B) = (if j = i then A - B else 0) + B := by
    split <;> ring
  change (∑ j, (if j = i then A else B)) / N = (A + (N-1 : ℝ) * B) / N
  simp_rw [he]
  rw [sum_add_distrib]
  simp
  ring

end JabinWang
