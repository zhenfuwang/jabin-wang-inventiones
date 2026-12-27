import Checks.RepulsionMode

/-!
# Uniform moment and force bounds for the repulsive cosine
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

noncomputable def row (j : Fin d) (i : Fin N) (x : Fin N → Cell d) :=
  ∑ l, sine j (x i - x l)

theorem row_eq (j : Fin d) (i : Fin N) (x : Fin N → Cell d) :
    row j i x = sine j (x i) * tensorSum N (cosinePotential j) x -
      cosinePotential j (x i) * tensorSum N (sine j) x := by
  simp only [row, tensorSum, sine, cosinePotential, Pi.sub_apply, sub_mul, sin_sub,
    sum_sub_distrib, mul_sum]

theorem gradient_row (j k : Fin d) (i : Fin N) (x : Fin N → Cell d) :
    jointPartial i k (potential j) x =
      if j = k then 4 * π * row j i x / N else 0 := by
  rw [partial_eq, particleRow, empiricalRowMean]
  by_cases h : j = k <;> simp [kernel, h, row, mul_sum]

theorem force_eq (j : Fin d) (x : Fin N → Cell d) :
    forceSquare (potential j) x =
      2 * rate * (∑ i, row j i x ^ 2) / (N:ℝ)^2 := by
  simp only [forceSquare, gradient_row, ite_pow, zero_pow (by decide : 2 ≠ 0),
    sum_ite_eq, Finset.mem_univ, if_true, div_pow, mul_pow, ← sum_div, ← mul_sum]
  unfold rate
  ring

theorem row_sq (j : Fin d) (i : Fin N) (x : Fin N → Cell d) :
    row j i x ^ 2 ≤ tensorSum N (cosinePotential j) x ^ 2 + tensorSum N (sine j) x ^ 2 := by
  rw [row_eq]
  let c := cosinePotential j (x i)
  let u := sine j (x i)
  let C := tensorSum N (cosinePotential j) x
  let S := tensorSum N (sine j) x
  have he : u^2 + c^2 = 1 := sin_sq_add_cos_sq _
  change (u*C - c*S)^2 ≤ C^2 + S^2
  calc
    _ ≤ (u^2 + c^2) * (C^2 + S^2) := by linarith only [sq_nonneg (c*C + u*S)]
    _ = _ := by rw [he, one_mul]

theorem force_bound (hN : 0 < N) (j : Fin d) (x : Fin N → Cell d) :
    forceSquare (potential j) x ≤ 2 * rate * (1 - potential j x) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hh := sum_le_sum (s := Finset.univ) (fun i _ => row_sq j i x)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  rw [force_eq,deficit,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (by norm_num) rate_pos).le
  field_simp
  linarith only [hh]

theorem second (hN : 0 < N) (j : Fin d) :
    (∫ x, (1 - potential j x)^2 ∂base N d) ≤ 4 := by
  let C := tensorSum N (cosinePotential j)
  let S := tensorSum N (sine j)
  have hC := (((cos_mode j).observable.tensorSum N).pow 4).integrable (base N d)
  have hS := (((sin_mode j).observable.tensorSum N).pow 4).integrable (base N d)
  have hu := potential_test (N := N) j
  have hv : JointPeriodicTest (fun x => 1 - potential j x) :=
    joint_of_periodic (contDiff_const.sub hu.1) fun a x => by rw [hu.2.1 a x]
  have hi := ((JointPeriodicTest.observable hv).pow 2).integrable (base N d)
  have hb : (∫ x, (1 - potential j x)^2 ∂base N d) ≤
      ∫ x, 2 * (C x ^ 4 + S x ^ 4) / (N:ℝ)^2 ∂base N d := by
    refine integral_mono hi (((hC.add hS).const_mul 2).div_const _) fun x => ?_
    dsimp only
    rw [deficit, div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    change (C x ^ 2 + S x ^ 2)^2 ≤ 2 * (C x ^ 4 + S x ^ 4)
    linarith only [sq_nonneg (C x ^ 2 - S x ^ 2)]
  refine hb.trans ?_
  unfold C S
  rw [integral_div, integral_const_mul, integral_add hC hS,
    div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)]
  have hc := ((cos_mode j).moments N).2
  have hs := ((sin_mode j).moments N).2
  unfold tensorMoment at hc hs
  unfold base
  linarith only [hc,hs]

end Checks.Repulsion

end JabinWang
