import Checks.LineKernel
import JabinWang.SingularObservation

/-!
# Vanishing of the horizontal flux against a vertical density
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


open SingularFlow

theorem horizontal {u : Cell 2 → ℝ} (hu : Integrable u (torusVolume 2))
    (hs : ∀ x y : Cell 2, x 1 = y 1 → u x = u y) (hψ : PeriodicTest ψ) :
    (∫ x, u x * cellPartial 0 ψ x ∂torusVolume 2) = 0 := by
  let m := (volume : Measure ℝ).restrict (Ico 0 1)
  haveI : IsProbabilityMeasure m := ⟨by simp [m]⟩
  have hm : torusVolume 2 = Measure.pi (fun _ : Fin 2 => m) :=
    Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ)) (fun _ => Ico 0 1)
  have hi := (hψ.partial 0).integrable_mul_right hu
  rw [hm] at hi ⊢
  let L := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hp := (measurePreserving_finTwoArrow m).symm MeasurableEquiv.finTwoArrow
  let g := fun x => u x * cellPartial 0 ψ x
  have hf := hp.integrable_comp_of_integrable hi
  rw [← hp.integral_comp' g]
  change (∫ z, (g ∘ L.symm) z ∂m.prod m) = _
  rw [integral_prod_symm _ hf]
  have he (y : ℝ) : (∫ x, (g ∘ L.symm) (x,y) ∂m) = 0 := by
    change (∫ x, u (L.symm (x,y)) * cellPartial 0 ψ (L.symm (x,y)) ∂m) = 0
    have ha (x) : u (L.symm (x,y)) = u (L.symm (0,y)) := hs _ _ rfl
    refine (integral_congr_ae (ae_of_all _ fun x => congrArg (· * cellPartial 0 ψ (L.symm (x,y))) (ha x))).trans ?_
    rw [integral_const_mul, horizontal_integral hψ y, mul_zero]
  exact (integral_congr_ae (ae_of_all m he)).trans (integral_zero _ _)

end Checks.Lacunary

end JabinWang
