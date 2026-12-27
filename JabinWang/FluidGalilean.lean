import JabinWang.FluidFrame
import JabinWang.FluidMeanConservation

/-!
# Galilean invariance of the periodic velocity equation and the mean-zero reduction
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


variable {p : Scalar} {T : ℝ}

theorem Smooth.imbalance_sub_const (hf : Smooth f) (u : Velocity) (σ b : ℝ) :
    imbalance u σ (f - fun _ => b) = imbalance u σ f := by
  simp only [imbalance,dt,transport,laplace,dx,dy,hf.D_const_sub]

theorem Smooth.imbalance_frame (hf : Smooth f) (a : Cell 2) (u : Velocity) (σ : ℝ) :
    imbalance (relativeVelocity a u) σ (inFrame a f) = inFrame a (imbalance u σ f) := by
  rw [imbalance,hf.dt_frame,hf.laplace_frame,transport,dx,dy,hf.partial_frame,hf.partial_frame]
  funext z
  simp only [relativeVelocity,inFrame,imbalance,transport,Function.comp_apply,Pi.sub_apply,
    Pi.add_apply,Pi.mul_apply,Pi.smul_apply, smul_eq_mul,dx,dy]
  ring

theorem SmoothVelocity.momentum_frame (hu : SmoothVelocity u) (a : Cell 2) (σ : ℝ)
    (j : Fin 2) :
    momentum (relativeVelocity a u) σ j = inFrame a (momentum u σ j) :=
  (((hu j).in_frame a).imbalance_sub_const (relativeVelocity a u) σ (a j)).trans
    ((hu j).imbalance_frame a u σ)

/-- A constant translation speed can be chosen independently of the solution. -/
theorem Equation5.galilean (he : Equation5 u p σ T) (hu : SmoothVelocity u)
    (hp : Smooth p) (a : Cell 2) :
    Equation5 (relativeVelocity a u) (inFrame a p) σ T := by
  intro t ht
  constructor
  · intro x
    rw [hu.div_relative,inFrame_apply]
    exact (he t ht).1 _
  intro j x
  rw [hu.momentum_frame,hp.partial_frame,inFrame_apply,inFrame_apply]
  exact (he t ht).2 j _

theorem SmoothVelocity.mean_relative (hu : SmoothVelocity u) (a : Cell 2) (j : Fin 2) (t : ℝ) :
    mean (relativeVelocity a u j) t = mean (u j) t - a j := by
  rw [relativeVelocity,((hu j).in_frame a).mean_sub (Smooth.constant _)]
  have h := integral_cell_shift ((hu j).slice t).2 (t • a)
  simp only [mean,inFrame_apply]
  simpa using congrArg (· - a j) h

def initialMean (u : Velocity) : Cell 2 := fun j => mean (u j) 0

theorem Equation5.centered (he : Equation5 u p σ T) (hu : SmoothVelocity u)
    (hp : Smooth p) :
    Equation5 (relativeVelocity (initialMean u) u) (inFrame (initialMean u) p) σ T ∧
    ∀ s ∈ Icc 0 T, ∀ j, mean (relativeVelocity (initialMean u) u j) s = 0 := by
  refine ⟨he.galilean hu hp _,fun s hs j => ?_⟩
  rw [hu.mean_relative,he.mean_conserved hu hp hs,initialMean,sub_self]

theorem restore_velocity (a : Cell 2) (u : Velocity) (j : Fin 2) (t : ℝ) (x : Cell 2) :
    relativeVelocity a u j (t,x - t • a) + a j = u j (t,x) := by
  rw [relativeVelocity_apply,sub_add_cancel,sub_add_cancel]

theorem restore_scalar (a : Cell 2) (p : Scalar) (t : ℝ) (x : Cell 2) :
    inFrame a p (t,x - t • a) = p (t,x) := by
  rw [inFrame_apply,sub_add_cancel]

end

end Fluid

end JabinWang
