import JabinWang.GreenTransport
import JabinWang.PeriodicSmoothing

/-!
# Smooth nonnegative periodic approximations of cell indicators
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

/-- One bounded sequence works simultaneously for all finite measures
absolutely continuous with respect to the cell volume. -/
theorem indicator_tests {S : Set (Cell m)} (hS : MeasurableSet S) :
    ∃ u : ℕ → Cell m → ℝ, (∀ n, PeriodicTest (u n)) ∧ (∀ n y, 0 ≤ u n y) ∧
      ∀ μ : Measure (Cell m), [IsFiniteMeasure μ] → μ ≪ torusVolume m →
        Tendsto (fun n => ∫ y, u n y ∂μ) atTop (𝓝 (μ.real S)) := by
  let p := fun y : Cell m => fun j => Int.fract (y j)
  have hp : Measurable p := measurable_pi_lambda _ fun j => (measurable_pi_apply j).fract
  let g := S.indicator (fun _ => (1:ℝ))
  let f := g ∘ p
  have hf : Measurable f := (measurable_const.indicator hS).comp hp
  have hb (x) : ‖f x‖ ≤ 1 := by
    by_cases h : p x ∈ S <;> simp [f,g,h]
  have hi : Integrable f (torusVolume m) :=
    Integrable.of_bound hf.aestronglyMeasurable _ (ae_of_all _ hb)
  have hh (b : Fin m → ℤ) : Function.Periodic f (fun j => (b j : ℝ)) := by
    intro y
    exact congrArg g (funext fun j => Int.fract_add_intCast (y j) (b j))
  have hl := periodic_locallyIntegrable hh hi
  let u := fun n y => smoothSeq volume f n y ^ 2
  have hu (n) : PeriodicTest (u n) :=
    ⟨(smoothSeq_smooth hl n).pow 2,fun b y =>
      congrArg (· ^ 2) (smoothSeq_periodic (μ := volume) (hh b) n y)⟩
  refine ⟨u,hu,fun _ _ => sq_nonneg _,?_⟩
  intro μ _ ha
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun n => u n y) atTop (𝓝 (g y)) := by
    have hc : ∀ᵐ y ∂torusVolume m, p y = y :=
      (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)).mono fun _ hy =>
        funext fun j => Int.fract_eq_self.mpr (hy j trivial)
    filter_upwards [ha.ae_le hc,ha.ae_le (ae_restrict_of_ae (smoothSeq_ae hl))] with y hy hey
    have he : f y ^ 2 = g y := by
      by_cases hm : y ∈ S <;> simp [f,g,hy,hm]
    rw [← he]
    exact hey.pow 2
  have ht := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (hu n).1.continuous.aestronglyMeasurable) (integrable_const (μ := μ) _)
    (fun n => ae_of_all _ fun y => by
      unfold u
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (smoothSeq_bound hb _ _)) hlim
  have hz : (∫ y, g y ∂μ) = μ.real S := by
    unfold g
    rw [integral_indicator_const _ hS,smul_eq_mul,mul_one]
  rwa [hz] at ht

end Shear.Green

end

end JabinWang
