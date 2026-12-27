import JabinWang.InviscidQuotient

/-!
# The spatial logarithmic chain rule for a weak divergence

An L¹ Laplacian suffices. The square term is obtained by testing the
divergence against a quotient, with no pointwise second derivatives.
-/

namespace JabinWang.Inviscid
open MeasureTheory Finset
open scoped ENNReal

variable {d : ℕ} {p k : Cell d → ℝ} {G : Fin d → Cell d → ℝ} {B c σ : ℝ}

theorem RegularSlice.log_divergence (h : RegularSlice p G c B) (hc : 0 < c)
    (hd : CellDivergence (fun j x => σ * G j x) k) :
    CellDivergence (fun j x => σ * (G j x / p x))
      (fun x => k x / p x - σ * ∑ j, (G j x / p x) ^ 2) := by
  let U := fun j x => G j x / p x
  have hm (j) : Measurable (U j) := (h.measurable j).div h.continuous.measurable
  have hu (j) : MemLp (U j) ∞ (torusVolume d) := h.score hc j
  have hi : Integrable (fun x => k x / p x) (torusVolume d) := by
    simp only [div_eq_mul_inv]
    exact hd.integrable.mul_of_top_left (h.inverse hc)
  have hs (j) (_ : j ∈ Finset.univ) : Integrable (fun x => (U j x) ^ 2) (torusVolume d) := by
    simp only [sq]
    exact ((hu j).integrable le_top).mul_of_top_left (hu j)
  refine ⟨fun j => measurable_const.mul (hm j),
    (hd.scalar.div h.continuous.measurable).sub
      (measurable_const.mul (Finset.measurable_sum _ fun j _ => (hm j).pow_const 2)),
    fun j => (hu j).const_mul σ,
    hi.sub ((integrable_finset_sum _ hs).const_mul σ), ?_⟩
  intro ψ hψ
  let X := fun j x => σ * U j x * cellPartial j ψ x
  let Y := fun j x => σ * (U j x) ^ 2 * ψ x
  have hx (j) : Integrable (X j) (torusVolume d) :=
    (hψ.partial j).integrable_mul_right (((hu j).integrable le_top).const_mul σ)
  have hy (j) (_ : j ∈ Finset.univ) : Integrable (Y j) (torusVolume d) :=
    hψ.integrable_mul_right ((hs j (mem_univ _)).const_mul σ)
  have ha (x) : (k x / p x - σ * ∑ j, (G j x / p x) ^ 2) * ψ x =
      ψ x / p x * k x - ∑ j, Y j x := by
    simp only [Y, U, ← sum_mul, ← mul_sum]
    ring
  have hb (j x) : σ * G j x * (cellPartial j ψ x / p x - G j x / p x * (ψ x / p x)) =
      X j x - Y j x := by
    dsimp [X, Y, U]
    ring
  have hq := h.divide_test hc hψ hd
  simp only [hb, integral_sub (hx _) (hy _ (mem_univ _)), sum_sub_distrib] at hq
  have hik : Integrable (fun x => ψ x / p x * k x) (torusVolume d) := by
    refine (hψ.integrable_mul_right hi).congr (ae_of_all _ fun x => ?_)
    ring
  simp only [ha, integral_sub hik (integrable_finset_sum _ hy), integral_finset_sum _ hy]
  rw [hq, neg_sub, sub_right_comm, sub_self, zero_sub]

end JabinWang.Inviscid
