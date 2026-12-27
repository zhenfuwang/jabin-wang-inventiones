import JabinWang.FluidVelocity

/-!
# Helmholtz decomposition and a periodic primitive for curl-free fields
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

def SmoothVelocity (u : Velocity) := ∀ i, Smooth (u i)

theorem smooth_induced (hf : Smooth f) : SmoothVelocity (induced f) := induced_smooth hf

/-- A periodic pressure potential, normalized to have zero spatial mean. -/
def potential (u : Velocity) : Scalar := induced (u 0) 1 - induced (u 1) 0

theorem induced_add (hf : Smooth f) (hg : Smooth g) (j : Fin 2) :
    induced (f + g) j = induced f j + induced g j := by
  funext z
  obtain ⟨s,x⟩ := z
  simp only [Pi.add_apply, induced_apply, mul_add]
  exact integral_add (((hf.slice s).reflect x).integrable_mul_right ((biot_integrable 1).integrable j))
    (((hg.slice s).reflect x).integrable_mul_right ((biot_integrable 1).integrable j))

theorem induced_sub (hf : Smooth f) (hg : Smooth g) (j : Fin 2) :
    induced (f - g) j = induced f j - induced g j := by
  funext z
  obtain ⟨s,x⟩ := z
  simp only [Pi.sub_apply, induced_apply, mul_sub]
  exact integral_sub (((hf.slice s).reflect x).integrable_mul_right ((biot_integrable 1).integrable j))
    (((hg.slice s).reflect x).integrable_mul_right ((biot_integrable 1).integrable j))

theorem induced_zero_slice (h : ∀ x, f (t,x) = 0) (j : Fin 2) (x : Cell 2) :
    induced f j (t,x) = 0 := by simp [induced_apply, h]

theorem induced_dx_dy (hf : Smooth f) (z : Point) :
    induced (dx f) 0 z + induced (dy f) 1 z = 0 := by
  have h := congrFun (induced_div hf) z
  simpa only [divergence, dx, dy, induced_deriv hf, Pi.add_apply, Pi.zero_apply] using h

theorem induced_dy_dx (hf : Smooth f) (t : ℝ) (x : Cell 2) :
    induced (dx f) 1 (t,x) - induced (dy f) 0 (t,x) = f (t,x) - mean f t := by
  simpa only [curl, dx, dy, induced_deriv hf, Pi.sub_apply] using induced_curl hf t x

namespace SmoothVelocity

theorem potential_smooth (hu : SmoothVelocity u) : Smooth (potential u) :=
  (induced_smooth (hu 0) 1).sub (induced_smooth (hu 1) 0)

theorem smooth_curl (hu : SmoothVelocity u) : Smooth (curl u) :=
  ((hu 1).derivative _).sub ((hu 0).derivative _)

theorem smooth_div (hu : SmoothVelocity u) : Smooth (divergence u) :=
  ((hu 0).derivative _).add ((hu 1).derivative _)

theorem potential_dx (hu : SmoothVelocity u) : dx (potential u) = induced (divergence u) 1 := by
  rw [potential, dx, (induced_smooth (hu 0) 1).D_sub (induced_smooth (hu 1) 0),
    induced_deriv (hu 0), induced_deriv (hu 1), divergence,
    induced_add ((hu 0).derivative _) ((hu 1).derivative _)]
  funext z
  simp only [Pi.add_apply, Pi.sub_apply]
  exact sub_eq_add_neg _ _ |>.trans (congrArg (_ + ·)
    (neg_eq_of_add_eq_zero_right (induced_dx_dy (hu 1) z)))

theorem potential_dy (hu : SmoothVelocity u) : dy (potential u) = -induced (divergence u) 0 := by
  rw [potential, dy, (induced_smooth (hu 0) 1).D_sub (induced_smooth (hu 1) 0),
    induced_deriv (hu 0), induced_deriv (hu 1), divergence,
    induced_add ((hu 0).derivative _) ((hu 1).derivative _)]
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  change induced (dy (u 0)) 1 z - _ = _
  linarith [induced_dx_dy (hu 0) z]

/-- The spatial mean is the harmonic component. The remaining terms are
the velocity induced by the curl and the gradient of the potential. -/
theorem decompose (hu : SmoothVelocity u) (t : ℝ) (x : Cell 2) (j : Fin 2) :
    u j (t,x) - mean (u j) t =
      induced (curl u) j (t,x) + D (spaceAxis j) (potential u) (t,x) := by
  have hc : induced (curl u) j = induced (dx (u 1)) j - induced (dy (u 0)) j :=
    induced_sub ((hu 1).derivative _) ((hu 0).derivative _) _
  rw [hc, potential, (induced_smooth (hu 0) 1).D_sub (induced_smooth (hu 1) 0),
    induced_deriv (hu 0), induced_deriv (hu 1), Pi.sub_apply, Pi.sub_apply]
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> decide) with rfl | rfl
  · change u 0 (t,x) - mean (u 0) t = _ + (induced (dx (u 0)) 1 (t,x) -
      induced (dx (u 1)) 0 (t,x))
    linarith [induced_dy_dx (hu 0) t x]
  · change u 1 (t,x) - mean (u 1) t = _ + (induced (dy (u 0)) 1 (t,x) -
      induced (dy (u 1)) 0 (t,x))
    linarith [induced_dy_dx (hu 1) t x]

theorem primitive (hu : SmoothVelocity u) (hc : ∀ x, curl u (t,x) = 0)
    (hm : ∀ j, mean (u j) t = 0) (j : Fin 2) (x : Cell 2) :
    u j (t,x) = D (spaceAxis j) (potential u) (t,x) := by
  simpa only [hm, sub_zero, induced_zero_slice hc, zero_add] using hu.decompose t x j

theorem recover_mean (hu : SmoothVelocity u) (hd : ∀ x, divergence u (t,x) = 0)
    (j : Fin 2) (x : Cell 2) :
    induced (curl u) j (t,x) = u j (t,x) - mean (u j) t := by
  have h : D (spaceAxis j) (potential u) (t,x) = 0 := by
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> decide) with rfl | rfl
    · exact (congrFun hu.potential_dx (t,x)).trans (induced_zero_slice hd _ x)
    · rw [show D (spaceAxis (1 : Fin 2)) = dy from rfl, hu.potential_dy,
        Pi.neg_apply, induced_zero_slice hd, neg_zero]
  simpa only [h, add_zero] using (hu.decompose t x j).symm

theorem recover (hu : SmoothVelocity u) (hd : ∀ x, divergence u (t,x) = 0)
    (hm : ∀ j, mean (u j) t = 0) (j : Fin 2) (x : Cell 2) :
    induced (curl u) j (t,x) = u j (t,x) := by
  rw [hu.recover_mean hd, hm, sub_zero]

end SmoothVelocity

end

end Fluid

end JabinWang
