import JabinWang.GreenEnergyIntegral

/-!
# An explicit logarithmic or Newtonian kernel on the torus
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Metric Concentration

variable {n k : ℕ}

/-- The sum of the squared chord lengths divided by two. -/
def separation (x y : Cell m) :=
  ∑ j, (1 - Real.cos ((x j - y j) * Waves.k))

theorem separation_eq (x y : Cell m) :
    square (x + (-offset m - y)) = separation x y := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (x + (-offset m - y)) j * Waves.k = (x j - y j) * Waves.k + π := by
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,offset,Waves.k]
    ring
  rw [cosine,h,Real.cos_add_pi]
  exact (sub_eq_add_neg _ _).symm

/-- A nonnegative kernel with an infinite value at coincident torus
positions. It is a logarithm in dimension two and a shifted inverse
power in higher dimensions. -/
def singular (x y : Cell m) : ℝ≥0∞ :=
  let d := separation x y
  let s := poleOrder m
  if d = 0 then ⊤ else ENNReal.ofReal
    (if s = 0 then Real.log (ceiling m) - Real.log d else
      (d ^ (-s) - ceiling m ^ (-s)) / s)

theorem singular_self (x : Cell m) : singular x x = ⊤ := by
  simp [singular,separation]

theorem potential_at_pole (hs : 0 ≤ s) {z : Cell m} (hz : square z = 0) :
    Tendsto (fun n => potential (scale n) s z) atTop atTop := by
  have ht : Tendsto scale atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scale_limit,Eventually.of_forall fun n => (scale_mem n).1⟩
  rcases hs.eq_or_lt with he|he
  · subst s
    have he (n : ℕ) : potential (scale n) 0 z =
        log (1+2*(m:ℝ)) + -log (scale n) := by
      rw [potential,if_pos rfl,logBarrier,shifted,hz,add_zero,sub_eq_add_neg]
    simp only [he]
    exact tendsto_atTop_add_const_left _ _
      (tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp ht))
  simp only [potential_eq he.ne',barrier,shifted,hz,add_zero,sub_eq_add_neg]
  apply Tendsto.atTop_div_const he
  refine tendsto_atTop_add_const_right _ _ ?_
  exact ((tendsto_rpow_atTop he).comp (tendsto_inv_nhdsGT_zero.comp ht)).congr'
    (Eventually.of_forall fun n => (Real.rpow_neg_eq_inv_rpow (scale n) s).symm)

theorem pair_limit (hm : 1 < m) (x y : Cell m) :
    Tendsto (fun n => ENNReal.ofReal (pair n x y)) atTop (𝓝 (singular x y)) := by
  let z := x + (-offset m - y)
  have he : square z = separation x y := separation_eq _ _
  unfold singular
  dsimp only
  split_ifs with h h'
  · exact ENNReal.tendsto_ofReal_atTop.comp (potential_at_pole (pole_nonneg hm) (he.trans h))
  · have ht : Tendsto (fun n => shifted (scale n) z) atTop (𝓝 (separation x y)) := by
      simpa only [shifted,he,zero_add] using scale_limit.add_const (square z)
    simp only [pair,potential,if_pos h']
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.sub (ht.log h))
  have ht : Tendsto (fun n => shifted (scale n) z) atTop (𝓝 (separation x y)) := by
    simpa only [shifted,he,zero_add] using scale_limit.add_const (square z)
  simp only [pair,potential_eq h',barrier]
  exact ENNReal.tendsto_ofReal (((ht.rpow_const (Or.inl h)).sub
    tendsto_const_nhds).div_const _)

end Shear.Green

end

end JabinWang
