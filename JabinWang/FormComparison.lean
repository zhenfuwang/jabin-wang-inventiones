import JabinWang.FormBound
import JabinWang.TorusMultiplier

/-!
# Comparison of the first-order and quadratic test bounds
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset EnergyTest
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {φ k g : Cell d → ℝ} {p q a b A B C : ℝ}

theorem EnergyTest.square_grid (hφ : PeriodicTest φ) (x : Cell d) :
    gridCost (fun y => φ y ^ 2) x ≤ ((d:ℝ) + 1) * energy φ x := by
  have he (j : Fin d) :
      cellPartial j (fun y => φ y ^ 2) x = (2 * φ x) * cellPartial j φ x := by
    have hx := ((hφ.1.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv
    rw [cellPartial,hx,ContinuousLinearMap.smul_apply,smul_eq_mul]
    simp [cellPartial,two_mul]
  have hb (j : Fin d) : ‖cellPartial j (fun y => φ y ^ 2) x‖ ≤
      φ x ^ 2 + cellPartial j φ x ^ 2 := by
    rw [he,Real.norm_eq_abs,abs_le]
    constructor
    · nlinarith [sq_nonneg (φ x + cellPartial j φ x)]
    nlinarith [sq_nonneg (φ x - cellPartial j φ x)]
  rw [gridCost,abs_of_nonneg (sq_nonneg _)]
  refine (add_le_add le_rfl (sum_le_sum (s := univ) fun j _ => hb j)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,energy,← lengthSq]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (lengthSq_nonneg φ x)]

theorem TorusMultiplier.formMultiplier (h : TorusMultiplier k) : FormMultiplier k := by
  obtain ⟨B,hB,hb⟩ := h.bound
  refine ⟨B * (d + 1),by positivity,h.integrable,fun φ hφ => ?_⟩
  have ht := square_test hφ
  have hv := hb _ ht
  rw [← ht.gridCost_integral] at hv
  simp only [abs_mul,abs_pow,sq_abs] at hv
  rw [mul_assoc,cost,← integral_const_mul]
  exact hv.trans (mul_le_mul_of_nonneg_left
    (integral_mono ht.gridCost_integrable ((energy_integrable hφ).const_mul _)
      (square_grid hφ)) hB)

theorem FormBound.absolute (h : FormBound k C) : FormBound (fun x => |k x|) C :=
  h.mono h.integrable.abs.aestronglyMeasurable (ae_of_all _ fun _ => (abs_abs _).le)

theorem FormBound.of_bound (hm : AEStronglyMeasurable k (torusVolume d)) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂torusVolume d, |k x| ≤ C) : FormBound k C := by
  have hi : Integrable k (torusVolume d) := Integrable.of_bound hm C hb
  refine ⟨hC,hi,fun φ hφ => ?_⟩
  rw [cost,← integral_const_mul]
  refine integral_mono_ae ((square_test hφ).integrable_mul_right hi.abs)
    ((energy_integrable hφ).const_mul _) ?_
  filter_upwards [hb] with x hx
  exact mul_le_mul hx (le_add_of_nonneg_right (lengthSq_nonneg φ x)) (sq_nonneg _) hC

theorem FormMultiplier.dominated (h : FormMultiplier k) (hm : Measurable g) {D : ℝ}
    (hb : ∀ᵐ x ∂torusVolume d, ‖g x‖ ≤ D * (1 + ‖k x‖)) : FormMultiplier g := by
  obtain ⟨C,hC⟩ := h
  have ho : FormBound (fun _ : Cell d => (1:ℝ)) 1 :=
    FormBound.of_bound aestronglyMeasurable_const zero_le_one (ae_of_all _ fun _ => abs_one.le)
  refine ⟨_,((ho.add hC.absolute).const_mul D).mono hm.aestronglyMeasurable ?_⟩
  filter_upwards [hb] with x hx
  simp only [Real.norm_eq_abs] at hx
  exact hx.trans (le_abs_self _)

end JabinWang
