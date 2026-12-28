import JabinWang.GreenPairKernel

/-!
# Averaging the regularized kernel against an arbitrary finite measure
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Metric Concentration

variable {n k : ℕ}

def mean (ν : Measure (Cell m)) (n : ℕ) (y : Cell m) :=
  ∫ x, pair n x y ∂ν

theorem mean_start (ν : Measure (Cell m)) (n : ℕ) (y : Cell m) :
    mean ν n y = start ν (scale n) (-offset m - y) := rfl

theorem mean_nonneg (ν : Measure (Cell m)) (n : ℕ) (y : Cell m) :
    0 ≤ mean ν n y := integral_nonneg fun _ => pair_nonneg _ _ _

theorem mean_mono (hm : 1 < m) (ν : Measure (Cell m)) [IsFiniteMeasure ν] (y : Cell m) :
    Monotone fun n => mean ν n y := by
  intro n k h
  exact integral_mono (test_integrable ν (pair_test n y)) (test_integrable ν (pair_test k y))
    (fun x => pair_mono hm x y h)

theorem pair_integrable (μ ν : Measure (Cell m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) : Integrable (Function.uncurry (pair n)) (μ.prod ν) := by
  obtain ⟨B,hB⟩ := pair_bound m n
  exact Integrable.of_bound (pair_continuous m n).aestronglyMeasurable B
    (ae_of_all _ fun _ => hB _ _)

theorem mean_measurable (ν : Measure (Cell m)) [IsFiniteMeasure ν] (n : ℕ) :
    Measurable (mean ν n) := by
  have h : Measurable (Function.uncurry fun y x : Cell m => pair n x y) :=
    (pair_continuous m n).measurable.comp measurable_swap
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem mean_integrable (μ ν : Measure (Cell m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) : Integrable (mean ν n) μ := (pair_integrable ν μ n).integral_prod_right

theorem mean_symm (μ ν : Measure (Cell m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ) :
    (∫ y, mean ν n y ∂μ) = ∫ x, mean μ n x ∂ν := by
  unfold mean
  rw [← integral_integral_swap (pair_integrable ν μ n)]
  exact integral_congr_ae (ae_of_all _ fun x =>
    integral_congr_ae (ae_of_all _ fun y => pair_symm n x y))

theorem mean_volume (n : ℕ) (y : Cell m) :
    mean (torusVolume m) n y = ∫ x, potential (scale n) (poleOrder m) x ∂torusVolume m :=
  integral_cell_shift (potential_test m (scale_mem n).1 (poleOrder m)).2 _

end Shear.Green

end

end JabinWang
