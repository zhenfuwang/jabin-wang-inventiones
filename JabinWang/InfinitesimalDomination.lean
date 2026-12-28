import JabinWang.FormUniformSmall

/-!
# Domination and truncation for infinitesimally bounded potentials
-/

namespace JabinWang

open MeasureTheory Set Filter Real Finset EnergyTest
open scoped ENNReal Topology ContDiff

noncomputable section

variable {d : ℕ} {φ k g : Cell d → ℝ} {a b A B C ε δ : ℝ}

theorem InfinitesimalForm.dominated (h : InfinitesimalForm k) (hm : Measurable g) {D : ℝ}
    (he : ∀ᵐ x ∂torusVolume d, ‖g x‖ ≤ D * (1 + ‖k x‖)) : InfinitesimalForm g := by
  have hi := (h.multiplier.dominated hm he).choose_spec.integrable
  let A := |D| + 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨hi,fun ε hε => ?_⟩
  obtain ⟨B,hB,hb⟩ := h.test (ε/A) (div_pos hε hA)
  refine ⟨A * (1+B),by positivity,fun φ hφ => ?_⟩
  have ht := square_test hφ
  have hu := ht.integrable_mul_right h.integrable.abs
  have HH :
      (∫ x, |g x| * φ x ^ 2 ∂torusVolume d) ≤
        A * ((∫ x, φ x ^ 2 ∂torusVolume d) + ∫ x, |k x| * φ x ^ 2 ∂torusVolume d) := by
    rw [← integral_add ht.integrable hu,← integral_const_mul]
    refine integral_mono_ae (ht.integrable_mul_right hi.abs) ((ht.integrable.add hu).const_mul A) ?_
    filter_upwards [he] with x hx
    rw [← one_add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hx.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (le_add_of_nonneg_right zero_le_one)) (by positivity))) (sq_nonneg _)
  refine HH.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb φ hφ)) hA.le).trans_eq ?_)
  field_simp
  ring

open Existence

theorem FormApproximable.low_dimension (hd : d ≤ 1) (hm : Measurable k)
    (hp : ∀ b : Fin d → ℤ, Function.Periodic k (fun j => (b j : ℝ)))
    (hi : Integrable k (torusVolume d)) : FormApproximable k := by
  have ht : FormApproximation (truncate k) k := by
    intro ε hε
    filter_upwards [(truncate_tail hm hi).eventually (gt_mem_nhds (half_pos hε))] with n hn
    exact (FormBound.low_dimension hd (hi.sub (truncate_integrable hm hi n)) (le_of_lt hn)).swap
  exact ht.approximable (fun n => truncate_top hm n _) hm hp

end

end JabinWang
