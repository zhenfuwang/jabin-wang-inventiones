import JabinWang.InviscidLaw
import JabinWang.EntropyBudget
import JabinWang.PairSymmetry

/-!
# The bounded particle divergence in (15)

The empirical divergence has a single normalization by N. The
diagonal convention D(0) = 0 identifies the sum over all pairs with
the off-diagonal divergence of the particle drift.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Finset
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {f D : Cell d → ℝ} {t s L : ℝ} {μ : Measure (ℝ × (Fin N → Cell d))}

noncomputable def pairDiv (D : Cell d → ℝ) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  meanInteraction (fun x y => D (x - y)) z.2

noncomputable def totalDiv (f D : Cell d → ℝ) (z : ℝ × (Fin N → Cell d)) : ℝ :=
  liftSum N (fun _ => f) z + pairDiv D z

theorem pairDiv_rows (D : Cell d → ℝ) (z : ℝ × (Fin N → Cell d)) :
    pairDiv D z = ∑ i, particleRow D i z := by
  simp only [pairDiv, meanInteraction, pairSum, particleRow, empiricalRowMean, sum_div]

theorem pairDiv_bound (hb : ∀ x, |D x| ≤ L) (z : ℝ × (Fin N → Cell d)) :
    |pairDiv D z| ≤ N * L := by
  rw [pairDiv_rows]
  have hr (i : Fin N) : |particleRow D i z| ≤ L := by
    have hn := (Nat.cast_pos (α := ℝ)).mpr i.pos
    rw [particleRow, empiricalRowMean, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hb _).trans_eq
      (by simp [mul_comm]))
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hr i).trans_eq (by simp))

theorem pairDiv_integral [IsFiniteMeasure μ] (hm : Measurable D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) :
    Integrable (pairDiv D) μ ∧ (∫ z, pairDiv D z ∂μ) = functionDivergence μ D := by
  have hi (i : Fin N) (_ : i ∈ Finset.univ) : Integrable (particleRow D i) μ :=
    (particleRow_memLp hm hb i).integrable le_top
  simp_rw [show pairDiv D (N := N) = fun z => ∑ i, particleRow D i z from funext (pairDiv_rows D)]
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum univ hi, functionDivergence]
  refine sum_congr rfl fun i _ => ?_
  rw [pairRow_eq i (integrable_const _) hm hb hz]
  simp

theorem totalDiv_integral (h : ProbabilityData ρ t) (hs : s ∈ Icc 0 t)
    (hF : BoundedDivergence F f e) (hm : Measurable D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) :
    let ν := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    Integrable (totalDiv f D) ν ∧
    (∫ z, totalDiv f D z ∂ν) = (∫ z, liftSum N (fun _ => f) z ∂ν) + functionDivergence ν D ∧
    |∫ z, totalDiv f D z ∂ν| ≤ N * s * (divergenceSize f + L) := by
  intro ν
  haveI := h.spacetime_finite hs.2
  obtain ⟨hi, hi'⟩ := hF.integrable_sum (ρ := ρ) hs
  obtain ⟨hj, hj'⟩ := pairDiv_integral (μ := ν) hm hb hz
  refine ⟨hi.add hj, (integral_add hi hj).trans (congrArg (_ + ·) hj'), ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (integrable_const (μ := ν) (N * divergenceSize f + N * L)) ?_).trans_eq ?_
  · filter_upwards [hi'] with z hz'
    exact (abs_add_le _ _).trans (add_le_add hz' (pairDiv_bound hb z))
  · rw [integral_const, measureReal_def, h.spacetime_mass hs.2,
      ENNReal.toReal_ofReal hs.1, smul_eq_mul]
    ring

end JabinWang.Inviscid
