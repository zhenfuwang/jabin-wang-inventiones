import Checks.LacunaryLine
import Checks.LacunaryCancel
import Checks.LacunarySum

/-!
# The singular mean-field equation on the entire closed time interval
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


open SingularFlow

theorem flux (hσ : 0 ≤ σ) (s : ℝ) (hψ : PeriodicTest ψ) :
    cellFluxAction (density σ s)
      (torusVelocity lineKernel (shearField singularProfile) (density σ) shearBasis s) σ ψ =
      σ * ∫ x, density σ s x * cellPartial 1 (cellPartial 1 ψ) x ∂torusVolume 2 := by
  have hc : Continuous (density σ s) :=
    (continuous hσ).comp (f := fun x : Cell 2 => (s,x)) (continuous_const.prodMk continuous_id)
  have hi := cell_integrable hc
  have hu : Integrable (fun x => density σ s x *
      (singularProfile (x 1) + (density σ s x - 1))) (torusVolume 2) :=
    (singularProfile_cell_integrable.add (hi.sub (integrable_const 1))).bdd_mul
      hc.aestronglyMeasurable ⟨3/2,fun x => (limits hσ s x).2⟩
  have ha := horizontal hu (fun x y h => by rw [vertical h, h]) hψ
  have hb := horizontal hi (fun _ _ h => vertical h _ _) (hψ.partial 0)
  simp [cellFluxAction, Fin.sum_univ_two, velocity hσ, ha, hb]

theorem action (hσ : 0 ≤ σ) (hφ : ContDiff ℝ ∞ φ) (hper : SpacePeriodic φ) (s : ℝ) :
    (∫ x, density σ s x * backward σ φ (s,x) ∂torusVolume 2) =
      observe (Function.uncurry (density σ)) (testTime φ) s +
        movingFlux lineKernel (shearField singularProfile) shearBasis
          (Function.uncurry (density σ)) σ φ s := by
  have hc : Continuous (density σ s) :=
    (continuous hσ).comp (f := fun x : Cell 2 => (s,x)) (continuous_const.prodMk continuous_id)
  have ht : Continuous (fun x => testTime φ (s,x)) :=
    (testTime_continuous hφ).comp (continuous_const.prodMk continuous_id)
  have hi := cell_integrable (hc.mul ht)
  have hp := periodic_slice hφ hper s
  have hj := ((hp.partial 1).partial 1).integrable_mul_right (cell_integrable hc)
  simp only [backward, mul_add, mul_left_comm (density σ s _) σ]
  rw [integral_add hi (hj.const_mul _), integral_const_mul]
  exact congrArg (_ + ·) (flux hσ s hp).symm

theorem equation (hσ : 0 ≤ σ) (hT : 0 ≤ T) :
    SpaceTimeFluxEquation lineKernel (shearField singularProfile) (density σ) shearBasis σ T := by
  intro φ hφ hper hend
  have hh := heat hσ hT hφ hper hend
  have hi := moving_integrable (selected hσ T) pi_pos.le hT shearBasis_orthonormal
    (singularShear_current 1).1 lineKernel_mem hφ σ
  have ht : IntervalIntegrable (observe (Function.uncurry (density σ)) (testTime φ)) volume 0 T :=
    (observe_continuous (continuous hσ) (testTime_continuous hφ) T).intervalIntegrable_of_Icc hT
  simp_rw [action hσ hφ hper] at hh
  rw [intervalIntegral.integral_add ht hi] at hh
  change (∫ s in (0 : ℝ)..T, observe (Function.uncurry (density σ)) (testTime φ) s) +
    (∫ x, density σ 0 x * φ (0,x) ∂torusVolume 2) =
      -(∫ s in (0 : ℝ)..T, movingFlux lineKernel (shearField singularProfile) shearBasis
        (Function.uncurry (density σ)) σ φ s)
  linarith only [hh]

end Checks.Lacunary

end JabinWang
