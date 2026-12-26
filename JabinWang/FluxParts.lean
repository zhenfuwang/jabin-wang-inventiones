import JabinWang.TransportProduct
import JabinWang.PeriodicParts

/-!
# The source represented by the periodic flux

On each Sobolev slice, the weak transport product rule and two spatial
integrations by parts turn the flux action into the integral of a scalar
source. This source contains the Laplacian and the two contributions
from the divergence of the transport flux.
-/

namespace JabinWang
open MeasureTheory

variable {d : ℕ} {v : Fin d → Cell d → ℝ} {f r : Cell d → ℝ}
  {D : InteractionFields (Cell d) d} {M : ℝ}

/-- The spatial action of the transport and diffusion terms against a
periodic test on a single time slice. -/
noncomputable def cellFluxAction (r : Cell d → ℝ) (v : Fin d → Cell d → ℝ)
    (σ : ℝ) (ψ : Cell d → ℝ) : ℝ :=
  ∑ j, ((∫ x, (r x * v j x) * cellPartial j ψ x ∂torusVolume d) +
    σ * (∫ x, r x * cellPartial j (cellPartial j ψ) x ∂torusVolume d))

/-- Both the Laplacian and the weak divergence of the flux belong to L¹. -/
theorem SpatialSobolev.flux_source_integrable (h : SpatialSobolev r D M)
    (hv : ∀ j, Integrable (v j) (torusVolume d)) (hf : Integrable f (torusVolume d)) (σ : ℝ) :
    Integrable (fun x => σ * (∑ j, D.hess (finProdFinEquiv (j, j)) x) -
      ((∑ j, v j x * D.grad j x) + r x * f x)) (torusVolume d) := by
  have hl (j : Fin d) (_ : j ∈ Finset.univ) :=
    (h.hess (finProdFinEquiv (j, j))).first.1
  exact ((integrable_finset_sum Finset.univ hl).const_mul σ).sub (h.transport_integrable hv hf)

/-- The distributional action of the flux equals the pairing with the
integrable source, using the weak divergence identity of the velocity. -/
theorem SpatialSobolev.flux_pairing (h : SpatialSobolev r D M)
    (hv : ∀ j, Integrable (v j) (torusVolume d)) (hf : Integrable f (torusVolume d))
    (hd : ∀ φ, PeriodicTest φ → (∫ x, f x * φ x ∂torusVolume d) =
      -(∑ j, ∫ x, v j x * cellPartial j φ x ∂torusVolume d))
    (σ : ℝ) {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) :
    cellFluxAction r v σ ψ = ∫ x, (σ * (∑ j, D.hess (finProdFinEquiv (j, j)) x) -
      ((∑ j, v j x * D.grad j x) + r x * f x)) * ψ x ∂torusVolume d := by
  have hi (j : Fin d) (_ : j ∈ Finset.univ) :=
    hψ.integrable_mul_right (h.hess (finProdFinEquiv (j, j))).first.1
  have ht := hψ.integrable_mul_right (h.transport_integrable hv hf)
  rw [cellFluxAction, Finset.sum_add_distrib, h.transport_pairing hv hf hd hψ,
    ← Finset.mul_sum]
  simp_rw [h.diffusion_pairing hψ, sub_mul, mul_assoc σ, Finset.sum_mul]
  rw [integral_sub ((integrable_finset_sum Finset.univ hi).const_mul σ) ht,
    integral_const_mul, integral_finset_sum Finset.univ hi, sub_eq_add_neg, add_comm]

end JabinWang
