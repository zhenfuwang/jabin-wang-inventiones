import JabinWang.EnergyDissipation
import JabinWang.EnergyTransport

/-!
# Coercive diffusion comparison with a variable reserve for gradient errors
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace SingularFlow
open Inviscid

variable {d : ℕ} {ι : Type*} {A : CellAction d ι} {κ : KernelDistribution d}
  {s t T τ σ c b B C B' C' M L : ℝ}
  {r v : ℝ → Cell d → ℝ} {ψ : Cell d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p q : Cell d → ℝ} {P Q V W : Fin d → Cell d → ℝ}

open FlowEnergy

variable {α : ℝ}

noncomputable def penalty (α τ σ C : ℝ) := (σ-τ)^2 / α * C^2

theorem penalty_nonneg (hα : 0 ≤ α) (τ σ C : ℝ) : 0 ≤ penalty α τ σ C :=
  mul_nonneg (div_nonneg (sq_nonneg _) hα) (sq_nonneg _)

theorem scalar_diffusion (hα : 0 < α) (τ σ x y : ℝ) (hy : |y| ≤ C) :
    -2 * ((τ*x - σ*y) * (x-y)) + (2*τ-α) * (x-y)^2 ≤ penalty α τ σ C := by
  have hu := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hy.trans (le_abs_self C)))
    (sq_nonneg (σ-τ))
  unfold penalty
  field_simp
  linarith only [hu,sq_nonneg (α*(x-y)-(σ-τ)*y)]

theorem diffusion (hp : Slice p P B C) (hq : Slice q Q B' C') (hα : 0 < α) (τ σ : ℝ) :
    -2 * (∑ j, ∫ x, (τ * P j x - σ * Q j x) * (P j x - Q j x) ∂torusVolume d) +
      (2*τ-α) * gradientGap P Q ≤ d * penalty α τ σ C' := by
  have hu (j : Fin d) :
      -2 * (∫ x, (τ * P j x - σ * Q j x) * (P j x - Q j x) ∂torusVolume d) +
        (2*τ-α) * squareGap (torusVolume d) (P j) (Q j) ≤ penalty α τ σ C' := by
    have h₁ := ((BoundedObservable.constant τ).mul (hp.grad j)).sub
      ((BoundedObservable.constant σ).mul (hq.grad j))
    have h₂ := (hp.grad j).sub (hq.grad j)
    have hi := (h₁.mul h₂).integrable (torusVolume d)
    have hj : Integrable (fun x => (P j x - Q j x)^2) (torusVolume d) := by
      simp only [sq]
      exact (h₂.mul h₂).integrable (torusVolume d)
    unfold squareGap
    rw [← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul _) (hj.const_mul _)]
    exact (integral_mono ((hi.const_mul (-2)).add (hj.const_mul (2*τ-α)))
      (integrable_const (penalty α τ σ C')) fun x =>
        scalar_diffusion hα τ σ _ _ (hq.bound j x)).trans_eq (by simp)
  rw [gradientGap,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun j _ => hu j

end SingularFlow

end JabinWang
