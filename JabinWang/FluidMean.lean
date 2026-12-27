import JabinWang.FluidMomentum

/-!
# The spatial mean obstruction to periodic pressure
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

namespace Smooth

theorem mean_add (hf : Smooth f) (hg : Smooth g) (t : ℝ) :
    mean (f + g) t = mean f t + mean g t :=
  integral_add (hf.slice t).integrable (hg.slice t).integrable

theorem mean_sub (hf : Smooth f) (hg : Smooth g) (t : ℝ) :
    mean (f - g) t = mean f t - mean g t :=
  integral_sub (hf.slice t).integrable (hg.slice t).integrable

theorem mean_laplace (hf : Smooth f) (t : ℝ) : mean (laplace f) t = 0 := by
  rw [laplace, dx, dy, ((hf.derivative _).derivative _).mean_add
    ((hf.derivative _).derivative _), (hf.derivative _).mean_partial,
    (hf.derivative _).mean_partial, add_zero]

/-- Time differentiation commutes with averaging on the fixed cell. -/
theorem mean_hasDerivAt (hf : Smooth f) (t : ℝ) :
    HasDerivAt (mean f) (mean (dt f) t) t := by
  have hi : Integrable (fun _ => (1 : ℝ)) (torusVolume 2) := integrable_const 1
  have hd := (hasFDerivAt_cellAverage hi hf.1 t).hasDerivAt
  have he := cellAverage_direction hi hf.1 t 1
  rw [(hasFDerivAt_cellAverage hi hf.1 t).fderiv] at he
  rw [he] at hd
  have h : cellAverage (fun _ => (1 : ℝ)) f = mean f := by
    funext s
    simp [cellAverage, mean]
  rw [h] at hd
  simpa only [one_smul, mean, dt, D] using hd

theorem mean_dt_zero (hf : Smooth f) (hm : ∀ s, mean f s = 0) (t : ℝ) :
    mean (dt f) t = 0 := by
  have he : mean f = fun _ => 0 := funext hm
  have hd := hf.mean_hasDerivAt t
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

end Smooth

theorem mean_smul (σ : ℝ) (f : Scalar) (t : ℝ) : mean (σ • f) t = σ * mean f t :=
  integral_const_mul σ _

namespace SmoothVelocity

theorem mean_curl (hu : SmoothVelocity u) (t : ℝ) : mean (curl u) t = 0 := by
  rw [curl, dx, dy, ((hu 1).derivative _).mean_sub ((hu 0).derivative _),
    (hu 1).mean_partial, (hu 0).mean_partial, sub_self]

theorem potential_mean (hu : SmoothVelocity u) (t : ℝ) : mean (potential u) t = 0 := by
  rw [potential, (induced_smooth (hu 0) 1).mean_sub (induced_smooth (hu 1) 0),
    induced_mean (hu 0), induced_mean (hu 1), sub_self]

theorem mean_transport (hu : SmoothVelocity u) (hd : divergence u = 0) (hf : Smooth f)
    (t : ℝ) : mean (transport u f) t = 0 := by
  have he : transport u f = dx (u 0 * f) + dy (u 1 * f) - divergence u * f := by
    unfold divergence transport dx dy
    rw [(hu 0).D_mul hf, (hu 1).D_mul hf]
    ring
  rw [he, hd, zero_mul, sub_zero, dx, dy,
    (((hu 0).mul hf).derivative _).mean_add (((hu 1).mul hf).derivative _),
    ((hu 0).mul hf).mean_partial, ((hu 1).mul hf).mean_partial, add_zero]

theorem mean_momentum (hu : SmoothVelocity u) (hd : divergence u = 0)
    (hm : ∀ j s, mean (u j) s = 0) (σ : ℝ) (i : Fin 2) (t : ℝ) :
    mean (momentum u σ i) t = 0 := by
  rw [momentum, imbalance, dt,
    (((hu i).derivative _).add (hu.transport_smooth (hu i))).mean_sub ((hu i).lap.smul σ),
    ((hu i).derivative _).mean_add (hu.transport_smooth (hu i)), hu.mean_transport hd (hu i),
    mean_smul, (hu i).mean_laplace, mul_zero, add_zero, sub_zero]
  exact (hu i).mean_dt_zero (hm i) t

end SmoothVelocity

end

end Fluid

end JabinWang
