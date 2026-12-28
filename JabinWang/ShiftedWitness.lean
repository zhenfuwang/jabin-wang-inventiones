import JabinWang.ShiftedSpatial
import JabinWang.ShiftedTangent

/-!
# Admissibility of the mixed trial and its Hessian identity
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s : ℝ}

namespace ShiftTrial

variable (D : ShiftTrial N d T)

theorem density_top : MemLp D.density ⊤ (region N d T) :=
  region_top D.continuous.measurable D.continuous.continuousOn

theorem dx_top (i : Fin N) (j : Fin d) : MemLp (dx i j D.density) ⊤ (region N d T) :=
  region_top (D.dx_continuous i j).measurable (D.dx_continuous i j).continuousOn

theorem action_top (i : Fin N) (j : Fin d) :
    MemLp (fun z => action (D.density z) (dx i j D.density z)) ⊤ (region N d T) := by
  have hc : Continuous (fun z => action (D.density z) (dx i j D.density z)) :=
    ((D.dx_continuous i j).pow 2).div D.continuous (fun z => (D.positive z).ne')
  exact region_top hc.measurable hc.continuousOn

def witness : Trial (region N d T) (Axis N d) where
  p := D.density
  w j := dx j.1 j.2 D.density
  nonneg z := (D.positive z).le
  measurable := D.continuous.measurable
  field j := (D.dx_continuous j.1 j.2).measurable
  mass := D.density_top.integrable le_top
  current j := (D.dx_top j.1 j.2).integrable le_top
  positive := D.positive
  entropy := (region_top D.entropy_continuous.measurable
    D.entropy_continuous.continuousOn).integrable le_top
  action j := (D.action_top j.1 j.2).integrable le_top

theorem gradient : Gradient D.witness.toState :=
  gradient_smooth _ D.joint (fun _ _ => rfl)

/-- Differentiating the pressure instead of the density produces
the two terms in the action of the interaction distribution. -/
theorem hessian (i : Fin N) (a j : Fin d) (z : SpaceTime N d) :
    dx i j (dx i a D.potential) z =
      D.density z * dx i j (dx i a D.u.val) z +
        dx i j D.density z * dx i a D.u.val z := by
  have he : (fun x => dx i a D.potential (z.1,x)) =
      fun x => D.density (z.1,x) * dx i a D.u.val (z.1,x) :=
    funext fun x => D.potential_dx i a (z.1,x)
  have hb := (D.joint z.1).1.differentiable (by simp) z.2
  have hc := (partial_joint (D.u.moving.slice z.1) i a).1.differentiable (by simp) z.2
  have hd := congrArg (fun f => fderiv ℝ f z.2 (Pi.single i (Pi.single j 1))) he
  dsimp only at hd
  erw [fderiv_mul hb hc] at hd
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at hd
  rw [mul_comm (dx i j D.density z)]
  exact hd

end ShiftTrial

end

end Existence

end JabinWang
