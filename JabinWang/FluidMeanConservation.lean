import JabinWang.FluidPressure

/-!
# Conservation of the spatial mean velocity on the closed time interval
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}


variable {T : ℝ} {p : Scalar}

theorem SmoothVelocity.mean_transport_at (hu : SmoothVelocity u) (hf : Smooth f)
    (hd : ∀ x, divergence u (t,x) = 0) : mean (transport u f) t = 0 := by
  have he : transport u f = dx (u 0 * f) + dy (u 1 * f) - divergence u * f := by
    unfold divergence transport dx dy
    rw [(hu 0).D_mul hf, (hu 1).D_mul hf]
    ring
  have h : Smooth (divergence u) := ((hu 0).derivative _).add ((hu 1).derivative _)
  have hz : mean (divergence u * f) t = 0 := by simp [mean,hd]
  rw [he,dx,dy,((((hu 0).mul hf).derivative _).add (((hu 1).mul hf).derivative _)).mean_sub
    (h.mul hf),hz,(((hu 0).mul hf).derivative _).mean_add (((hu 1).mul hf).derivative _),
    ((hu 0).mul hf).mean_partial,((hu 1).mul hf).mean_partial,add_zero,sub_zero]

theorem Equation5.mean_derivative (he : Equation5 u p σ T) (hu : SmoothVelocity u)
    (hp : Smooth p) (ht : t ∈ Icc 0 T) (j : Fin 2) : HasDerivAt (mean (u j)) 0 t := by
  have h : mean (momentum u σ j) t = 0 := by
    have hh := (he t ht).2 j
    simpa only [mean,hh] using hp.mean_partial j t
  rw [momentum,imbalance,dt,
    (((hu j).derivative _).add (hu.transport_smooth (hu j))).mean_sub ((hu j).lap.smul σ),
    ((hu j).derivative _).mean_add (hu.transport_smooth (hu j)),
    hu.mean_transport_at (hu j) (he t ht).1,mean_smul,(hu j).mean_laplace,
    mul_zero,add_zero,sub_zero] at h
  exact (h ▸ (hu j).mean_hasDerivAt t : HasDerivAt (mean (u j)) 0 t)

/-- No restriction on the initial mean or the viscosity is needed. -/
theorem Equation5.mean_conserved (he : Equation5 u p σ T) (hu : SmoothVelocity u)
    (hp : Smooth p) (ht : t ∈ Icc 0 T) (j : Fin 2) :
    mean (u j) t = mean (u j) 0 := by
  have hl := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun _ => (0 : ℝ)) (C := 0)
    (fun s hs => (he.mean_derivative hu hp (t := s) hs j).hasDerivWithinAt)
    (fun _ _ => by simp) t ht
  simpa [sub_eq_zero] using hl

theorem Equation5.zero_mean (he : Equation5 u p σ T) (hu : SmoothVelocity u)
    (hp : Smooth p) (hz : ∀ j, mean (u j) 0 = 0) :
    ∀ s ∈ Icc 0 T, ∀ j, mean (u j) s = 0 :=
  fun _ ht j => (he.mean_conserved hu hp ht j).trans (hz j)

end

end Fluid

end JabinWang
