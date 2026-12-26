import JabinWang.TorusReferenceData

/-!
# Transport and diffusion at equilibrium

For a stationary density with zero interaction and external flux equal
to the diffusive flux, the two terms cancel on every spatial test. This
checks the sign and the coefficient of diffusion for varying densities.
-/

namespace JabinWang.Checks
open MeasureTheory Filter
open scoped RealInnerProductSpace

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stationary_flux {p : Cell d → ℝ} {g : Fin d → Cell d → ℝ}
    {F : Cell d → E} {e : Fin d → E} {σ t : ℝ}
    (hg : ∀ j, TorusPartial p (g j) j)
    (hb : ∀ j, ∀ᵐ x ∂torusVolume d, p x * ⟪F x, e j⟫ = σ * g j x) :
    TorusFluxEquation 0 F (fun _ => p) e σ t := by
  intro ψ hψ η _ _
  have hz (i : Fin d) (x : Cell d) : kernelConvolution 0 i p x = 0 :=
    tendsto_const_nhds.limUnder_eq
  have hflux (s : ℝ) :
      cellFluxAction p (torusVelocity 0 F (fun _ => p) e s) σ ψ = 0 := by
    simp only [cellFluxAction, torusVelocity, hz, zero_smul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have he : (∫ x, p x * ⟪F x, e j⟫ * cellPartial j ψ x ∂torusVolume d) =
        σ * ∫ x, g j x * cellPartial j ψ x ∂torusVolume d := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hb j] with x hx using by rw [hx, mul_assoc]
    rw [he, hg j _ (hψ.partial j), mul_neg, neg_add_cancel]
  simp [hflux]

end JabinWang.Checks
