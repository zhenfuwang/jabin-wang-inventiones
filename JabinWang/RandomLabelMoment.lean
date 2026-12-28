import JabinWang.RandomLabel
import JabinWang.DensityImage

/-!
# Moments at a fixed label under a randomly placed bias
-/

namespace JabinWang
open MeasureTheory Finset Real
open scoped ENNReal

variable {X : Type*} {N : ℕ} {u : X → ℝ}

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}

local notation "ν" => Measure.pi (fun _ : Fin N => μ)

/-- If the moment under the one-site bias diverges, it also diverges at
each fixed label of the mixture, irrespective of the number of labels. -/
theorem randomLabel_moment (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (hf : Measurable f) (i : Fin N)
    (hi : Integrable (fun x => f (x i)) (lawOfDensity ν (randomLabel N u))) :
    Integrable (fun x => u x * f x) μ := by
  have h := (density_integrable (randomLabel_measurable N hu)
    (ae_of_all ν (randomLabel_nonneg hp)) _).mp hi
  have ha := measurePreserving_eval (fun _ : Fin N => μ) i
  rw [← ha.integrable_comp (hu.mul hf).aestronglyMeasurable]
  refine (h.norm.const_mul (N : ℝ)).mono'
    (((hu.mul hf).comp ha.measurable).aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖u (x i) * f (x i)‖ ≤ N * ‖randomLabel N u x * f (x i)‖
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (hp _),
    Real.norm_of_nonneg (randomLabel_nonneg hp _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_randomLabel hp x i) (norm_nonneg _)

theorem randomLabel_square (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (i : Fin N) (hi : MemLp (randomLabel N u) 2 ν) : MemLp u 2 μ := by
  have ha := measurePreserving_eval (fun _ : Fin N => μ) i
  rw [← ha.map_eq,memLp_map_measure_iff hu.aestronglyMeasurable ha.measurable.aemeasurable]
  refine (hi.const_mul (N : ℝ)).mono' (hu.comp ha.measurable).aestronglyMeasurable ?_
  filter_upwards with x
  change ‖u (x i)‖ ≤ N * randomLabel N u x
  rw [Real.norm_of_nonneg (hp _)]
  exact le_randomLabel hp x i

end JabinWang
