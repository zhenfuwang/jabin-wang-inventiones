import JabinWang.SkewRepresentation

/-!
# Eliminating the Hessian in the weak drift action
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p : Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A A' : Potential d} {D : Cell d → E} {φ ψ : SpaceTime N d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

/-- The Hessian portion of the product rule has zero contraction with
the skew potential. The remaining term acts on the weak gradient. -/
theorem Potential.contraction (A : Potential d) (x : Cell d) (p : ℝ)
    (v y : Fin d → ℝ) (M : Fin d → Fin d → ℝ) (hm : ∀ j k, M j k = M k j) :
    -(∑ j, ∑ k, (v k * y j + p * M j k) * A.coeff j k x) =
      ∑ k, v k * ∑ j, A.coeff k j x * y j := by
  have hz : (∑ j, ∑ k, p * M j k * A.coeff j k x) = 0 := by
    have he : (∑ j, ∑ k, p * M j k * A.coeff j k x) =
        -(∑ j, ∑ k, p * M j k * A.coeff j k x) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [A.skew k j,hm k j,mul_neg]
    linarith only [he]
  simp only [add_mul,sum_add_distrib,hz,add_zero]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_neg_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [A.skew j k]
  ring

end Skew

end

end JabinWang
