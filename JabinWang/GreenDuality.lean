import JabinWang.GreenLimit

/-!
# Testing the occupation law by convolution and exchanging the integrals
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

theorem blur_shift (hu : PeriodicTest u) (n : ℕ) (y : Cell m) :
    blur n u y =
      ∫ c, u (-offset m - c) * kernel n (y+c) ∂torusVolume m := by
  have hh := (kernel_test m n).product (hu.reflect (y - offset m))
  unfold blur
  rw [← integral_cell_shift hh.2 y]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [show y - offset m - (x+y) = -offset m - x by abel,add_comm x y,mul_comm])

/-- Duality with the regularized charge, normalized by its mass. -/
theorem probe_integral (hu : PeriodicTest u) (n : ℕ) (μ : Measure (Cell m)) [IsFiniteMeasure μ] :
    let v := fun c => u (-offset m - c) * (probe μ (scale n) c / mass m n)
    Integrable v (torusVolume m) ∧
      (∫ c, v c ∂torusVolume m) = (∫ y, blur n u y ∂μ) := by
  intro v
  let f := fun c y : Cell m => u (-offset m - c) * kernel n (y+c)
  have he (c) : v c = (∫ y, f c y ∂μ) := by
    unfold v probe f kernel
    rw [integral_const_mul,integral_div]
  have ht := (kernel_test m n).1.continuous
  have hc : Continuous (Function.uncurry f) :=
    (hu.1.continuous.comp (continuous_const.sub continuous_fst)).mul
      (ht.comp (continuous_snd.add continuous_fst))
  obtain ⟨B,hb⟩ := hu.bounded
  obtain ⟨C,hh⟩ := (kernel_test m n).bounded
  have hi : Integrable (Function.uncurry f) ((torusVolume m).prod μ) := by
    refine Integrable.of_bound hc.aestronglyMeasurable (B*C) (ae_of_all _ fun z => ?_)
    change ‖u (-offset m - z.1) * kernel n (z.2+z.1)‖ ≤ B*C
    rw [norm_mul]
    exact mul_le_mul (hb _) (hh _) (norm_nonneg _) ((norm_nonneg _).trans (hb 0))
  rw [funext he]
  exact ⟨hi.integral_prod_left,(integral_integral_swap hi).trans
    (integral_congr_ae (ae_of_all _ fun y => (blur_shift hu n y).symm))⟩

end Shear.Green

end

end JabinWang
