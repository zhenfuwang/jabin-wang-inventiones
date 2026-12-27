import JabinWang.KernelRepresentative
import JabinWang.InviscidNull

/-!
# Kernel hypotheses with essential bounds in Theorem 2

The velocity and divergence are measurable periodic representatives.
Their size and the oddness identity are only required almost everywhere.
The distributional divergence is tested by ordinary periodic functions.
Integrability of the velocity follows from the size hypothesis.
-/

namespace JabinWang.Inviscid
open MeasureTheory

variable {d : ℕ} {K J : Fin d → Cell d → ℝ} {D H : Cell d → ℝ} {A L : ℝ}

def EssentialOdd (K : Fin d → Cell d → ℝ) (A : ℝ) : Prop :=
  1 < d ∧ ∀ j,
    (∀ᵐ x ∂torusVolume d, |K j x| * ‖torusPoint x‖ ≤ A) ∧
    (∀ᵐ x ∂torusVolume d, K j (-x) = -K j x)

structure EssentialKernel (K : Fin d → Cell d → ℝ) (D : Cell d → ℝ) (A L : ℝ) : Prop where
  measurable : ∀ j, Measurable (K j)
  periodic : ∀ j, ∀ b : Fin d → ℤ, Function.Periodic (K j) (fun k => (b k : ℝ))
  nonneg : 0 ≤ A
  velocity : (∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A) ∨ EssentialOdd K A
  div_measurable : Measurable D
  div_periodic : ∀ b : Fin d → ℤ, Function.Periodic D (fun k => (b k : ℝ))
  bound : ∀ᵐ x ∂torusVolume d, |D x| ≤ L
  divergence : ∀ φ, PeriodicTest φ →
    kernelDiv (functionKernel K) () φ = ∫ x, D x * φ x ∂torusVolume d

structure NormalizedKernel (K J : Fin d → Cell d → ℝ) (D H : Cell d → ℝ) (A L : ℝ) : Prop where
  agree : ∀ j, K j =ᵐ[volume] J j
  agree_div : D =ᵐ[volume] H
  kernel : IntegrableKernel J H
  velocity : VelocityBound J A
  bound : ∀ x, |H x| ≤ L
  zero : ∀ j, J j 0 = 0
  zero_div : H 0 = 0
  odd : EssentialOdd K A → OddVelocity J A

theorem EssentialKernel.div_nonneg (h : EssentialKernel K D A L) : 0 ≤ L := by
  obtain ⟨x, hx⟩ := h.bound.exists
  exact (abs_nonneg _).trans hx

theorem EssentialKernel.representatives (h : EssentialKernel K D A L) (hd : 0 < d) :
    ∃ J, (∀ j, Representative (K j) (J j)) ∧ VelocityBound J A ∧
      (EssentialOdd K A → OddVelocity J A) := by
  by_cases ho : EssentialOdd K A
  · choose J hJ hs hb using fun i => odd_representative h.nonneg (h.measurable i)
      (h.periodic i) (ho.2 i).1 (ho.2 i).2
    have hv : OddVelocity J A := ⟨h.nonneg, hs, hb⟩
    exact ⟨J, hJ, Or.inr ⟨ho.1, hv⟩, fun _ => hv⟩
  · have hb := h.velocity.resolve_right ho
    choose J hJ hs using fun i => bounded_representative hd h.nonneg (h.measurable i)
      (h.periodic i) (hb i)
    exact ⟨J, hJ, Or.inl hs, fun he => (ho he).elim⟩

theorem EssentialKernel.normalize (h : EssentialKernel K D A L) (hd : 0 < d) :
    ∃ J H, NormalizedKernel K J D H A L := by
  obtain ⟨J, hJ, hv, ho⟩ := h.representatives hd
  obtain ⟨H, hH, hb⟩ := bounded_representative hd h.div_nonneg h.div_measurable h.div_periodic h.bound
  have ha (j) := (hJ j).agree
  refine ⟨J, H, ha, hH.agree, ?_, hv, hb, fun j => (hJ j).zero, hH.zero, ho⟩
  apply hv.kernel (fun j => (hJ j).measurable) (fun j => (hJ j).periodic)
    hH.measurable hH.periodic hb
  intro φ hφ
  rw [← functionKernel_congr ha, h.divergence _ hφ]
  have he : D =ᵐ[torusVolume d] H := ae_restrict_of_ae hH.agree
  exact integral_congr_ae (he.mul (ae_eq_refl _))

theorem EssentialKernel.integrable (h : EssentialKernel K D A L) (hd : 0 < d) :
    IntegrableKernel K D := by
  obtain ⟨J, H, he⟩ := h.normalize hd
  exact ⟨h.measurable, h.periodic, fun j => (he.kernel.integrable j).congr
    (ae_restrict_of_ae (he.agree j).symm), h.div_measurable, h.div_periodic,
    he.kernel.divergence.integrable.congr (ae_restrict_of_ae he.agree_div.symm), h.divergence⟩

end JabinWang.Inviscid
