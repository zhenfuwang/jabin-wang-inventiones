import JabinWang.FluidHodge

/-!
# The curl of the two-dimensional momentum equation
-/

namespace JabinWang
namespace Fluid

open MeasureTheory Set Filter SquareGreen
open scoped ContDiff Topology

noncomputable section

variable {f g : Scalar} {u : Velocity} {σ t : ℝ} {z : Point}

/-- The left-hand side of the scalar advection-diffusion equation. -/
def imbalance (u : Velocity) (σ : ℝ) (f : Scalar) : Scalar :=
  dt f + transport u f - σ • laplace f

/-- The vector field which must be a pressure gradient in (5). -/
def momentum (u : Velocity) (σ : ℝ) : Velocity := fun i => imbalance u σ (u i)

namespace Smooth

theorem lap_sub (hf : Smooth f) (hg : Smooth g) :
    laplace (f - g) = laplace f - laplace g := by
  unfold laplace dx dy
  rw [hf.D_sub hg, hf.D_sub hg,
    (hf.derivative _).D_sub (hg.derivative _), (hf.derivative _).D_sub (hg.derivative _)]
  abel

theorem lap_commute (hf : Smooth f) (v : Point) : D v (laplace f) = laplace (D v f) := by
  unfold laplace dx dy
  rw [((hf.derivative _).derivative _).D_add ((hf.derivative _).derivative _)]
  congr 1
  · rw [(hf.derivative _).commute v, hf.commute v]
  · rw [(hf.derivative _).commute v, hf.commute v]

end Smooth

namespace SmoothVelocity

theorem transport_smooth (hu : SmoothVelocity u) (hf : Smooth f) : Smooth (transport u f) :=
  ((hu 0).mul (hf.derivative _)).add ((hu 1).mul (hf.derivative _))

theorem momentum_smooth (hu : SmoothVelocity u) (σ : ℝ) : SmoothVelocity (momentum u σ) :=
  fun i => (((hu i).derivative _).add (hu.transport_smooth (hu i))).sub ((hu i).lap.smul σ)

theorem transport_deriv (hu : SmoothVelocity u) (hf : Smooth f) (v : Point) :
    D v (transport u f) =
      D v (u 0) * dx f + u 0 * D v (dx f) + (D v (u 1) * dy f + u 1 * D v (dy f)) := by
  unfold transport dx dy
  rw [((hu 0).mul (hf.derivative _)).D_add ((hu 1).mul (hf.derivative _)),
    (hu 0).D_mul (hf.derivative _), (hu 1).D_mul (hf.derivative _)]

theorem curl_transport (hu : SmoothVelocity u) :
    dx (transport u (u 1)) - dy (transport u (u 0)) =
      transport u (curl u) + divergence u * curl u := by
  rw [dx, dy, hu.transport_deriv (hu 1), hu.transport_deriv (hu 0)]
  unfold transport curl divergence dx dy
  rw [((hu 1).derivative _).D_sub ((hu 0).derivative _),
    ((hu 1).derivative _).D_sub ((hu 0).derivative _),
    (hu 0).commute (spaceAxis 0) (spaceAxis 1), (hu 1).commute (spaceAxis 0) (spaceAxis 1)]
  ring

theorem momentum_deriv (hu : SmoothVelocity u) (j : Fin 2) (v : Point) (σ : ℝ) :
    D v (momentum u σ j) =
      dt (D v (u j)) + D v (transport u (u j)) - σ • laplace (D v (u j)) := by
  unfold momentum imbalance dt
  rw [(((hu j).derivative _).add (hu.transport_smooth (hu j))).D_sub ((hu j).lap.smul σ),
    ((hu j).derivative _).D_add (hu.transport_smooth (hu j)), (hu j).lap.D_smul,
    (hu j).lap_commute, (hu j).commute v]

/-- For incompressible velocity the last product vanishes. -/
theorem curl_momentum (hu : SmoothVelocity u) (σ : ℝ) :
    curl (momentum u σ) = imbalance u σ (curl u) + divergence u * curl u := by
  change D (spaceAxis 0) (momentum u σ 1) - D (spaceAxis 1) (momentum u σ 0) = _
  rw [hu.momentum_deriv, hu.momentum_deriv, imbalance]
  have ht := hu.curl_transport
  change D (spaceAxis 0) (transport u (u 1)) - D (spaceAxis 1) (transport u (u 0)) = _ at ht
  rw [show dt (curl u) = dt (dx (u 1)) - dt (dy (u 0)) from
      ((hu 1).derivative _).D_sub ((hu 0).derivative _) _,
    show laplace (curl u) = laplace (dx (u 1)) - laplace (dy (u 0)) from
      ((hu 1).derivative _).lap_sub ((hu 0).derivative _), smul_sub]
  unfold dx dy
  rw [show D (spaceAxis 0) (transport u (u 1)) =
    transport u (curl u) + divergence u * curl u + D (spaceAxis 1) (transport u (u 0)) from
    sub_eq_iff_eq_add.mp ht]
  abel

end SmoothVelocity

end

end Fluid

end JabinWang
