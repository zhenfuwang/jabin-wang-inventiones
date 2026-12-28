import Checks.SkewStrip
import JabinWang.SkewClosure

/-!
# A nonconstant first-order reference with two singular drifts
-/

namespace JabinWang

namespace Checks.SkewStrip

open MeasureTheory Filter Set Inviscid Skew StripCollision
open scoped ENNReal RealInnerProductSpace

noncomputable section

open Real

theorem tangent {r : ℝ → Cell 2 → ℝ} {t c C : ℝ}
    (hs : RegularSlice (r t) (cellPartial · (r t)) c C) (hv : Vertical (r t))
    {ψ : Cell 2 → ℝ} (hψ : PeriodicTest ψ) :
    (∑ j, ∫ x, strip.act 0 (cellPartial · (r t)) j x * cellPartial j ψ x ∂torusVolume 2) = 0 := by
  let G := cellPartial 1 (r t)
  have hi : Integrable (fun x => step x * G x) (torusVolume 2) :=
    (hs.integrable_grad 1).bdd_mul step_measurable.aestronglyMeasurable ⟨1,step_bound⟩
  have he := Lacunary.horizontal hi (fun x y h => congrArg₂ (· * ·)
    (show step x = step y from by simp only [step,h]) (hv.derivative 1 x y h)) hψ
  have hv₁ : symplecticEntry (n := 1) 0 1 = 1 := rfl
  have hv₂ : symplecticEntry (n := 1) 1 1 = 0 := rfl
  simp only [strip,Potential.act,Fin.sum_univ_two,hamiltonianMatrix,hv.flat,Pi.zero_apply,
    mul_zero,zero_mul,zero_add,add_zero,hv₁,hv₂,one_mul,integral_zero]
  exact he

theorem reference {σ T : ℝ} (hσ : 0 ≤ σ) (hT : 0 ≤ T) :
    Skew.ReferenceEquation strip lineKernel (shearField singularProfile)
      (Lacunary.density σ) shearBasis σ T := by
  have hr := (Lacunary.selected hσ T).regular pi_pos.le
  exact (tangent_reference (g := spatialGradient (Function.uncurry (Lacunary.density σ)))
    (Lacunary.reference hσ T) hT hr.slices
    (fun t _ hψ => tangent (r := Lacunary.density σ) (t := t) (hr.slices t)
      (fun _ _ he => Lacunary.vertical he σ t) hψ)).mpr (Lacunary.equation hσ hT).compact

end

end Checks.SkewStrip

end JabinWang
