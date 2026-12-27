import JabinWang.DualNorm
import JabinWang.PeriodicPrimitive

/-!
# An L¹ Poincaré estimate on the cell

Center the sign of a test, use the explicit periodic primitive and
pair back with the same test. This removes the lower-order norm from
the endpoint Sobolev estimate used in Proposition 2.
-/

namespace JabinWang
open MeasureTheory Real Finset
open scoped ContDiff

variable {d : ℕ} {φ : Cell d → ℝ}

noncomputable def cellCenter (φ : Cell d → ℝ) (x : Cell d) :=
  φ x - ∫ y, φ y ∂torusVolume d

theorem PeriodicTest.center (h : PeriodicTest φ) : PeriodicTest (cellCenter φ) :=
  ⟨h.1.sub contDiff_const, fun b x => by simp only [cellCenter, h.2 b x]⟩

theorem PeriodicTest.center_zero (h : PeriodicTest φ) :
    (∫ x, cellCenter φ x ∂torusVolume d) = 0 := by
  unfold cellCenter
  rw [integral_sub h.integrable (integrable_const _), integral_const, measureReal_univ_eq_one,
    one_smul, sub_self]

theorem PeriodicTest.center_variation (_h : PeriodicTest φ) :
    testVariation (cellCenter φ) = testVariation φ := by
  have he (j : Fin d) : cellPartial j (cellCenter φ) = cellPartial j φ := by
    funext x
    unfold cellPartial cellCenter
    rw [fderiv_sub_const]
  simp only [testVariation, he]

theorem PeriodicTest.poincare_zero (h : PeriodicTest φ)
    (hz : (∫ x, φ x ∂torusVolume d) = 0) :
    (∫ x, |φ x| ∂torusVolume d) ≤ 2 * testVariation φ := by
  let s := fun x => if 0 ≤ φ x then (1 : ℝ) else -1
  have hs : Measurable s :=
    Measurable.ite (measurableSet_le measurable_const h.1.continuous.measurable)
      measurable_const measurable_const
  have hb (x) : |s x| ≤ 1 := by unfold s; split <;> simp
  have hi : Integrable s (torusVolume d) :=
    Integrable.of_bound hs.aestronglyMeasurable 1 (ae_of_all _ hb)
  let m := ∫ x, s x ∂torusVolume d
  have hm : |m| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hi.norm (integrable_const _) hb).trans_eq (by simp))
  have hu : ∀ x, |s x - m| ≤ 2 :=
    fun x => (abs_sub _ _).trans ((add_le_add (hb x) hm).trans_eq (by norm_num))
  have hp : ∀ b : Fin d → ℤ, Function.Periodic (fun x => s x - m) (fun j => (b j : ℝ)) :=
    fun b x => by simp only [s, h.2 b x]
  obtain ⟨V, hmV, hpV, hbV, he⟩ := exists_periodic_primitive (by norm_num : (0 : ℝ) ≤ 2)
    (hs.sub measurable_const) hp hu (by
      rw [integral_sub hi (integrable_const _), integral_const, measureReal_univ_eq_one,
        one_smul]; exact sub_self _)
  let A : CellAction d Unit := fun _ ψ => ∫ x, (s x - m) * ψ x ∂torusVolume d
  have hn : PotentialSize A 2 :=
    ⟨by norm_num, fun _ => V, fun _ => he,
      fun _ j => ⟨hmV j, hpV j, ae_of_all _ (hbV j)⟩⟩
  have heq : A () φ = ∫ x, |φ x| ∂torusVolume d := by
    unfold A
    simp_rw [sub_mul]
    rw [integral_sub (h.integrable_mul_right hi) (h.integrable.const_mul m),
      integral_const_mul, hz, mul_zero, sub_zero]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only [s]
      split
      · next hx => rw [one_mul, abs_of_nonneg hx]
      · next hx => rw [neg_one_mul, abs_of_neg (not_le.mp hx)])
  rw [← heq]
  exact (le_abs_self _).trans ((potentialSize_iff_test_bound.mp hn).2.2 () _ h)

theorem PeriodicTest.poincare (h : PeriodicTest φ) :
    (∫ x, |cellCenter φ x| ∂torusVolume d) ≤ 2 * testVariation φ :=
  (h.center.poincare_zero h.center_zero).trans_eq (by rw [h.center_variation])

end JabinWang
