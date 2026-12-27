import JabinWang.EnergyTransport
import JabinWang.QuadraticDiffusion

/-!
# Diffusion mismatch with or without a positive lower viscosity
-/

namespace JabinWang
open MeasureTheory Filter Real Finset
open Set (Icc Ioc Ico Ioo)
open scoped ENNReal Topology RealInnerProductSpace

namespace FlowEnergy

open Inviscid

open RelativeFlow

variable {d : ℕ} {B C B' C' τ σ L M R : ℝ} {p q f g a : Cell d → ℝ}
  {V W P Q : Fin d → Cell d → ℝ}

/-- An upper bound on one component of the derivative of the squared distance. -/
def DiffusionCost (τ σ C C' ε : ℝ) : Prop :=
  ∀ x y : ℝ, |x| ≤ C → |y| ≤ C' → -2 * ((τ * x - σ * y) * (x - y)) ≤ ε

noncomputable def rootCost (τ σ C C' : ℝ) : ℝ :=
  2 * (√τ - √σ) ^ 2 * (C * C')

namespace DiffusionCost

theorem same (hτ : 0 ≤ τ) (C C' : ℝ) : DiffusionCost τ τ C C' 0 := by
  intro x y _ _
  linarith only [mul_nonneg hτ (sq_nonneg (x-y))]

theorem quadratic (hτ : 0 < τ) (σ C C' : ℝ) :
    DiffusionCost τ σ C C' (viscosityRate σ τ C') := by
  intro x y _ hy
  have hsq : y ^ 2 ≤ C' ^ 2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have h := mul_le_mul_of_nonneg_left hsq (sq_nonneg (σ - τ))
  unfold viscosityRate
  field_simp
  linarith only [h,sq_nonneg (2 * τ * (x-y) - (σ-τ) * y)]

theorem root (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (C C' : ℝ) :
    DiffusionCost τ σ C C' (rootCost τ σ C C') := by
  intro x y hx hy
  have he : -2 * ((τ * x - σ * y) * (x - y)) =
      2 * (√τ - √σ) ^ 2 * (x*y) - 2 * (√τ*x - √σ*y) ^ 2 := by
    rw [sub_sq,sub_sq,mul_pow,mul_pow,Real.sq_sqrt hτ,Real.sq_sqrt hσ]
    ring
  have hc : x * y ≤ C * C' := (le_abs_self _).trans ((abs_mul x y).le.trans
    (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)))
  rw [he]
  exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left hc (by positivity))

theorem linear (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hC' : 0 ≤ C') :
    DiffusionCost τ σ C C' (2 * |σ - τ| * (C * C')) := by
  intro x y hx hy
  refine (root hτ hσ C C' x y hx hy).trans ?_
  unfold rootCost
  have he : (√τ - √σ)^2 ≤ |σ - τ| := by
    have ha := abs_sub_le_iff.mpr (show √τ - √σ ≤ √τ + √σ ∧
      √σ - √τ ≤ √τ + √σ by constructor <;> linarith [Real.sqrt_nonneg σ,Real.sqrt_nonneg τ])
    calc
      _ = |√τ - √σ| * |√τ - √σ| := by rw [← sq,sq_abs]
      _ ≤ |√τ - √σ| * (√τ + √σ) := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ = |σ - τ| := by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg τ) (Real.sqrt_nonneg σ)),
          ← abs_mul,mul_comm,← sq_sub_sq,Real.sq_sqrt hτ,Real.sq_sqrt hσ,abs_sub_comm]
  gcongr

theorem sum {ε : ℝ} (h : DiffusionCost τ σ C C' ε)
    (hp : Slice p P B C) (hq : Slice q Q B' C') :
    -2 * (∑ j, ∫ x, (τ * P j x - σ * Q j x) * (P j x - Q j x) ∂torusVolume d) ≤
      d * ε := by
  rw [Finset.mul_sum]
  have hu (j : Fin d) :
      -2 * (∫ x, (τ * P j x - σ * Q j x) * (P j x - Q j x) ∂torusVolume d) ≤ ε := by
    have h₁ := ((BoundedObservable.constant τ).mul (hp.grad j)).sub
      ((BoundedObservable.constant σ).mul (hq.grad j))
    have h₂ := (hp.grad j).sub (hq.grad j)
    have hi := (h₁.mul h₂).integrable (torusVolume d)
    rw [← integral_const_mul]
    exact (integral_mono (hi.const_mul (-2)) (integrable_const ε) fun x =>
      h _ _ (hp.bound j x) (hq.bound j x)).trans_eq (by simp)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := univ) fun j _ => hu j

end DiffusionCost

end FlowEnergy

end JabinWang
