import JabinWang.SolenoidalRemainder
import JabinWang.TensorKernel

/-!
# Dimension-independent envelope for the bounded solenoidal term
-/

namespace JabinWang

open MeasureTheory Filter FirstOrder
open Finset
open scoped RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {u w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {i l : Fin N}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U L : Fin d → Cell d → ℝ} {K B G c M β s T : ℝ}
  {b ψ r : Cell d → ℝ} {g : Fin d → Cell d → ℝ}

/-- Essential Euclidean bound on the weak gradient, without a component
count in the bound for the scalar product. -/
structure GradientSize (g : Fin d → Cell d → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound : ∀ᵐ x ∂torusVolume d, ∑ j, g j x ^ 2 ≤ M ^ 2

theorem GradientSize.score (hm : GradientSize g M) (hr : RelativeFlow.State r g c G) :
    ∀ᵐ x ∂law r, ∑ j, RelativeFlow.score r g j x ^ 2 ≤ (M / c) ^ 2 := by
  unfold law
  refine (withDensity_absolutelyContinuous _ _).ae_le (hm.bound.mono fun x hx => ?_)
  simp only [RelativeFlow.score,div_pow,← Finset.sum_div]
  exact div_le_div₀ (sq_nonneg M) hx (pow_pos hr.positive _)
    (pow_le_pow_left₀ hr.positive.le (hr.lower x) _)

private theorem dot_bound {v w : Fin d → ℝ} {P : ℝ} (hb : 0 ≤ B) (hp : 0 ≤ P)
    (hv : ∑ j, v j ^ 2 ≤ B ^ 2) (hw : ∑ j, w j ^ 2 ≤ P ^ 2) :
    |∑ j, v j * w j| ≤ B * P := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hb hp)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ v w).trans
    (mul_le_mul hv hw (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem DiagonalDensity.remainder_bound (hl : DiagonalDensity κ L B)
    (hu : DiagonalPotential (kernelDiv κ) (fun _ => U) K) (hr : RelativeFlow.State r g c G)
    (hm : GradientSize g M) :
    ∀ᵐ x ∂law r, ∀ y, |rowFluctuation (law r) (remainderPair L U r g) x y| ≤
      2 * ((B + K) * (M / c)) := by
  haveI := hr.probability
  have hc := div_nonneg hm.nonneg hr.positive.le
  have hv (x) : ∑ j, U j x ^ 2 ≤ K ^ 2 := by simpa using hu.bound x
  filter_upwards [hm.score hr] with x hx
  have hb (y) : |remainderPair L U r g x y| ≤ (B + K) * (M / c) := by
    simp only [remainderPair,Inviscid.pairField,Pi.zero_apply,add_zero,sub_mul,sum_sub_distrib,
      add_mul]
    exact (abs_sub _ _).trans (add_le_add (dot_bound hl.nonneg hc (hl.bound _) hx)
      (dot_bound hu.nonneg hc (hv _) hx))
  have hi : |∫ y, remainderPair L U r g x y ∂law r| ≤ (B + K) * (M / c) := by
    simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
      norm_integral_le_of_norm_le_const (ae_of_all (law r) fun y =>
        show ‖remainderPair L U r g x y‖ ≤ _ from hb y)
  intro y
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb y) hi)

theorem LpGrowth.constant {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hB : 0 ≤ B) :
    LpGrowth μ (fun _ => B) B := by
  have h : LpGrowth μ (fun _ => 0) 0 := fun _ _ => ⟨MemLp.zero,by simp⟩
  simpa only [zero_add] using h.add_const hB
end JabinWang
