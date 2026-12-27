import JabinWang.FluidPressure

/-!
# Changing to a uniformly translating frame on the flat two-torus
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


/-- Lift of the coordinate change (t,x) ↦ (t,x+t a). -/
def frameMap (a : Cell 2) : Point →L[ℝ] Point :=
  let π := ContinuousLinearMap.fst ℝ ℝ (Cell 2)
  π.prod (ContinuousLinearMap.snd ℝ ℝ (Cell 2) + π.smulRight a)

theorem frameMap_apply (a : Cell 2) (z : Point) :
    frameMap a z = (z.1,z.2 + z.1 • a) := rfl

def inFrame (a : Cell 2) (f : Scalar) : Scalar := f ∘ frameMap a

def relativeVelocity (a : Cell 2) (u : Velocity) : Velocity :=
  fun j => inFrame a (u j) - fun _ => a j

theorem inFrame_apply (a : Cell 2) (f : Scalar) (t : ℝ) (x : Cell 2) :
    inFrame a f (t,x) = f (t,x + t • a) := rfl

theorem relativeVelocity_apply (a : Cell 2) (u : Velocity) (j : Fin 2) (t : ℝ) (x : Cell 2) :
    relativeVelocity a u j (t,x) = u j (t,x + t • a) - a j := rfl

theorem frameMap_time (a : Cell 2) :
    frameMap a (1,0) = (1,0) + a 0 • spaceAxis 0 + a 1 • spaceAxis (1 : Fin 2) := by
  ext j
  · simp [frameMap_apply,spaceAxis]
  · fin_cases j <;> simp [frameMap_apply,spaceAxis]

@[simp] theorem frameMap_space (a : Cell 2) (j : Fin 2) :
    frameMap a (spaceAxis j) = spaceAxis j := by simp [frameMap_apply,spaceAxis]

theorem Smooth.in_frame (hf : Smooth f) (a : Cell 2) : Smooth (inFrame a f) := by
  refine ⟨hf.1.comp (frameMap a).contDiff,fun b z => ?_⟩
  have he : frameMap a (0,fun j => ((b j : ℤ) : ℝ)) = (0,fun j => (b j : ℝ)) := by
    simp [frameMap_apply]
  simp only [inFrame,Function.comp_apply,map_add,he]
  exact hf.2 b _

theorem SmoothVelocity.relative (hu : SmoothVelocity u) (a : Cell 2) :
    SmoothVelocity (relativeVelocity a u) :=
  fun j => ((hu j).in_frame a).sub (Smooth.constant _)

theorem Smooth.D_frame (hf : Smooth f) (a : Cell 2) (v : Point) :
    D v (inFrame a f) = inFrame a (D (frameMap a v) f) := by
  funext z
  have h := (hf.differentiable (frameMap a z)).hasFDerivAt.comp z (frameMap a).hasFDerivAt
  unfold D inFrame
  rw [h.fderiv]
  rfl

theorem Smooth.partial_frame (hf : Smooth f) (a : Cell 2) (j : Fin 2) :
    D (spaceAxis j) (inFrame a f) = inFrame a (D (spaceAxis j) f) := by
  rw [hf.D_frame,frameMap_space]

theorem Smooth.dt_frame (hf : Smooth f) (a : Cell 2) :
    dt (inFrame a f) = inFrame a (dt f) + a 0 • inFrame a (dx f) + a 1 • inFrame a (dy f) := by
  rw [dt,hf.D_frame,frameMap_time]
  funext z
  simp [inFrame,dx,dy,D]

theorem Smooth.laplace_frame (hf : Smooth f) (a : Cell 2) :
    laplace (inFrame a f) = inFrame a (laplace f) := by
  rw [laplace,dx,dy,hf.partial_frame,hf.partial_frame,
    (hf.derivative _).partial_frame,(hf.derivative _).partial_frame]
  rfl

theorem Smooth.D_const_sub (hf : Smooth f) (c : ℝ) (v : Point) :
    D v (f - fun _ => c) = D v f := by
  rw [hf.D_sub (Smooth.constant c)]
  funext z
  simp [D]

theorem SmoothVelocity.D_relative (hu : SmoothVelocity u) (a : Cell 2) (i j : Fin 2) :
    D (spaceAxis i) (relativeVelocity a u j) = inFrame a (D (spaceAxis i) (u j)) := by
  rw [relativeVelocity, ((hu j).in_frame a).D_const_sub,(hu j).partial_frame]

theorem SmoothVelocity.div_relative (hu : SmoothVelocity u) (a : Cell 2) :
    divergence (relativeVelocity a u) = inFrame a (divergence u) := by
  rw [divergence,dx,dy,hu.D_relative,hu.D_relative]
  rfl

theorem SmoothVelocity.curl_relative (hu : SmoothVelocity u) (a : Cell 2) :
    curl (relativeVelocity a u) = inFrame a (curl u) := by
  rw [curl,dx,dy,hu.D_relative,hu.D_relative]
  rfl

end

end Fluid

end JabinWang
