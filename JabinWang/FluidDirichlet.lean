import JabinWang.FluidRelativeVorticity

/-!
# An exact identity for the velocity gradient on the periodic square
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


variable {v : Velocity}

/-- Frobenius norm squared of the spatial derivative matrix. -/
def gradSquare (u : Velocity) : Scalar :=
  dx (u 0) * dx (u 0) + dy (u 0) * dy (u 0) +
    dx (u 1) * dx (u 1) + dy (u 1) * dy (u 1)

def gradientGap (u v : Velocity) (t : ℝ) := mean (gradSquare (u - v)) t

theorem SmoothVelocity.sub (hu : SmoothVelocity u) (hv : SmoothVelocity v) :
    SmoothVelocity (u - v) := fun j => (hu j).sub (hv j)

theorem SmoothVelocity.curl_sub (hu : SmoothVelocity u) (hv : SmoothVelocity v) :
    curl (u - v) = curl u - curl v := by
  simp only [curl,Pi.sub_apply,dx,dy,(hu 1).D_sub (hv 1),(hu 0).D_sub (hv 0)]
  ring

theorem SmoothVelocity.div_sub (hu : SmoothVelocity u) (hv : SmoothVelocity v) :
    divergence (u - v) = divergence u - divergence v := by
  simp only [divergence,Pi.sub_apply,dx,dy,(hu 1).D_sub (hv 1),(hu 0).D_sub (hv 0)]
  ring

/-- The two mixed products left by the div-curl identity differ by
a periodic divergence and have the same integral. -/
theorem SmoothVelocity.dirichlet (hu : SmoothVelocity u) (t : ℝ) :
    mean (gradSquare u) t = mean (divergence u * divergence u) t + mean (curl u * curl u) t := by
  let a := u 0 * dy (u 1)
  let b := u 0 * dx (u 1)
  have ha : Smooth a := (hu 0).mul ((hu 1).derivative _)
  have hb : Smooth b := (hu 0).mul ((hu 1).derivative _)
  have hd : Smooth (divergence u) := ((hu 0).derivative _).add ((hu 1).derivative _)
  have hc := hu.smooth_curl
  have hw : Smooth (dx a - dy b) := (ha.derivative _).sub (hb.derivative _)
  have hz : mean (dx a - dy b) t = 0 := by
    rw [dx,dy,(ha.derivative _).mean_sub (hb.derivative _),ha.mean_partial,hb.mean_partial,sub_zero]
  have he : gradSquare u = divergence u * divergence u + curl u * curl u -
      ((dx a - dy b) + (dx a - dy b)) := by
    unfold gradSquare divergence curl a b dx dy
    rw [(hu 0).D_mul ((hu 1).derivative _),(hu 0).D_mul ((hu 1).derivative _),
      (hu 1).commute (spaceAxis 0) (spaceAxis (1 : Fin 2))]
    ring
  rw [he,((hd.mul hd).add (hc.mul hc)).mean_sub (hw.add hw),
    (hd.mul hd).mean_add (hc.mul hc),hw.mean_add hw,hz,add_zero,sub_zero]

theorem SmoothVelocity.gradientGap_eq (hu : SmoothVelocity u) (hv : SmoothVelocity v)
    (hd : ∀ x, divergence u (t,x) = 0) (hd' : ∀ x, divergence v (t,x) = 0) :
    gradientGap u v t = curlGap u v t := by
  rw [gradientGap,(hu.sub hv).dirichlet,hu.div_sub hv,hu.curl_sub hv]
  simp [mean,curlGap,squareGap,hd,hd',sq]

end

end Fluid

end JabinWang
