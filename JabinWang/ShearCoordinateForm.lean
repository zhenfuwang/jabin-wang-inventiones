import JabinWang.ShearCoordinateProjection
import JabinWang.ShearEnergyLaplace
import JabinWang.AbsoluteMultiplier
import JabinWang.FormComparison

/-!
# Form bounds on active coordinates and all one-coordinate speeds
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}


variable {a b δ r L : ℝ}

variable {d : ℕ} {ι : Fin m ↪ Fin d} {ν ξ : Measure (Cell d)}

theorem coordinates_energy (ι : Fin m ↪ Fin d) (hu : PeriodicTest u) :
    EnergyTest.cost (u ∘ coordinates ι) = EnergyTest.cost u := by
  have he := coordinates_preserving ι
  rw [test_cost_lap (coordinates_test hu ι),test_cost_lap hu]
  simp only [coordinates_lap hu,Function.comp_apply]
  exact congrArg₂ (· + ·) (integral_preserving he (EnergyTest.square_test hu).1.continuous.measurable)
    (integral_preserving he ((lap_continuous hu.1).neg.mul hu.1.continuous).measurable)

theorem bound_restrict (ι : Fin m ↪ Fin d) (hg : Measurable g)
    (hC : FormBound (g ∘ coordinates ι) C) : FormBound g C := by
  have hm := coordinates_preserving ι
  refine ⟨hC.nonneg,(hm.integrable_comp hg.aestronglyMeasurable).mp hC.integrable,fun u hu => ?_⟩
  have ht := hC.test _ (coordinates_test hu ι)
  rw [coordinates_energy ι hu] at ht
  rw [← integral_preserving hm (hg.abs.mul (EnergyTest.square_test hu).1.continuous.measurable)]
  exact ht

theorem form_restrict (ι : Fin m ↪ Fin d) (hg : Measurable g)
    (h : FormMultiplier (g ∘ coordinates ι)) : FormMultiplier g :=
  h.imp fun _ hC => bound_restrict ι hg hC

theorem coordinates_multiplier_low (hm : m ≤ 1) (ι : Fin m ↪ Fin d)
    (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    TorusMultiplier (g ∘ coordinates ι) := by
  rcases hm.eq_or_lt with rfl|hz
  · let v (t : ℝ) := g (fun _ => t)
    have hv : Measurable v := hg.comp (measurable_pi_lambda _ fun _ => measurable_id)
    have hf : Integrable v (volume.restrict (Ico 0 1)) := by
      apply ((torus_projection (0 : Fin 1)).integrable_comp hv.aestronglyMeasurable).mp
      exact hi.congr (ae_of_all _ fun x =>
        congrArg g (show x = (fun _ => x 0) from funext fun j =>
          congrArg x (Subsingleton.elim _ _)))
    have he : g ∘ coordinates ι = fun x : Cell d => v (x (ι 0)) := by
      funext x
      exact congrArg g (funext fun j => congrArg (fun k => x (ι k)) (Subsingleton.elim j 0))
    rw [he]
    exact coordinate_multiplier hf _
  have he : g ∘ coordinates ι = fun _ => g 0 := by
    funext x
    exact congrArg g (funext fun j => by have := j.isLt; omega)
  rw [he]
  exact TorusMultiplier.of_top (memLp_top_const _)

end Shear

end

end JabinWang
