import JabinWang.SkewFlux

/-!
# The logarithmic chain rule with a skew part in the diffusion
-/

namespace JabinWang

open MeasureTheory Filter Set Inviscid
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

namespace Potential

variable (A : Potential d)

variable {l k : Cell d → ℝ} {V : Fin d → Cell d → ℝ}

/-- The quotient belongs to the same divergence class. Only the
symmetric part contributes to the square of the logarithmic gradient. -/
theorem log_divergence (hl : RegularSlice l V c C) (hc : 0 < c)
    (hd : CellDivergence (A.act σ V) k) :
    CellDivergence (A.act σ (fun j x => V j x / l x))
      (fun x => k x / l x - σ * ∑ j, (V j x / l x)^2) := by
  let H j x := V j x / l x
  let X := A.act σ H
  have hm (j) : Measurable (H j) := (hl.measurable j).div hl.continuous.measurable
  have hn (j) : Measurable (X j) := A.act_measurable hm σ j
  have hu (j) : MemLp (H j) ∞ (torusVolume d) := hl.score hc j
  have hv (j) : MemLp (X j) ∞ (torusVolume d) :=
    memLp_top_of_bound (hn j).aestronglyMeasurable (A.limitBound σ (C/c))
      (ae_of_all _ fun x => A.act_bound (v := H)
        (fun i y => quotient_bound hc (hl.lower y) (hl.bound i y)) σ j x)
  have hi : Integrable (fun x => k x / l x) (torusVolume d) := by
    simp only [div_eq_mul_inv]
    exact hd.integrable.mul_of_top_left (hl.inverse hc)
  have hs (j) (_ : j ∈ Finset.univ) : Integrable (fun x => (H j x)^2) (torusVolume d) := by
    simp only [sq]
    exact ((hu j).integrable le_top).mul_of_top_left (hu j)
  refine ⟨hn,(hd.scalar.div hl.continuous.measurable).sub
    (measurable_const.mul (Finset.measurable_sum _ fun j _ => (hm j).pow_const 2)),
    hv,hi.sub ((integrable_finset_sum _ hs).const_mul σ),?_⟩
  intro ψ hψ
  let Y j x := X j x * H j x * ψ x
  have hx (j) := (hψ.partial j).integrable_mul_right ((hv j).integrable le_top)
  have hy (j) (_ : j ∈ Finset.univ) : Integrable (Y j) (torusVolume d) :=
    hψ.integrable_mul_right (((hv j).integrable le_top).mul_of_top_left (hu j))
  have ha (x) : (k x / l x - σ * ∑ j, (V j x / l x)^2) * ψ x =
      ψ x / l x * k x - ∑ j, Y j x := by
    rw [show (∑ j, Y j x) = (σ * ∑ j, (H j x)^2) * ψ x by
      simp only [Y,← Finset.sum_mul,X,A.work]]
    unfold H
    ring
  have hb (j x) : A.act σ V j x * (cellPartial j ψ x / l x - V j x / l x * (ψ x / l x)) =
      X j x * cellPartial j ψ x - Y j x := by
    dsimp only [Y,X,H]
    rw [A.quotient]
    ring
  have hq := hl.divide_test hc hψ hd
  simp only [hb,integral_sub (hx _) (hy _ (Finset.mem_univ _)),Finset.sum_sub_distrib] at hq
  have hik : Integrable (fun x => ψ x / l x * k x) (torusVolume d) := by
    refine (hψ.integrable_mul_right hi).congr (ae_of_all _ fun x => ?_)
    ring
  simp only [ha,integral_sub hik (integrable_finset_sum _ hy),integral_finset_sum _ hy]
  rw [hq,neg_sub,sub_right_comm,sub_self,zero_sub]

end Potential

end Skew

end

end JabinWang
