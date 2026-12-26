import JabinWang.CompactTime
import JabinWang.InteriorFlux

/-!
# Equation (2) with a single compactly supported space-time test

Compact time support suffices for the reference equation. The product
tests give the local flux equation, which extends to the closed interval
under the hypotheses of Theorem 1.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def CompactFluxEquation (κ : KernelDistribution d) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ t : ℝ) : Prop :=
  ∀ φ : ℝ × Cell d → ℝ, ContDiff ℝ ∞ φ → SpacePeriodic φ → CompactTime t φ →
    FluxTestIdentity κ F r e σ t φ

variable {κ : KernelDistribution d} {F : Cell d → E} {r : ℝ → Cell d → ℝ}
  {e : Fin d → E} {σ t c : ℝ} {f : Cell d → ℝ}

theorem SpaceTimeFluxEquation.compact (h : SpaceTimeFluxEquation κ F r e σ t) :
    CompactFluxEquation κ F r e σ t :=
  fun φ hd hp hc => h φ hd hp hc.terminal

theorem CompactFluxEquation.interior (h : CompactFluxEquation κ F r e σ t)
    (ht : 0 ≤ t) (hr : TorusReferenceData r t c) :
    InteriorFluxEquation κ F r e σ t := by
  intro ψ hψ η hη
  have he := h (fun z => ψ z.2 * η z.1) ((hψ.1.comp contDiff_snd).mul (hη.smooth.comp contDiff_fst))
    (fun b z => by simp only [Prod.snd_add, Prod.fst_add, add_zero, hψ.2 b z.2])
    (hη.product (fun z => ψ z.2))
  exact FluxTestIdentity.product he ht hr hψ hη.smooth hη.terminal

theorem compactFlux_iff_spaceTime (ht : 0 < t) (hr : TorusReferenceData r t c)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) :
    CompactFluxEquation κ F r e σ t ↔ SpaceTimeFluxEquation κ F r e σ t :=
  ⟨fun h => (interiorFlux_iff_spaceTime ht hr hκ hκ' he hF).mp (h.interior ht.le hr),
    fun h => h.compact⟩

end JabinWang
