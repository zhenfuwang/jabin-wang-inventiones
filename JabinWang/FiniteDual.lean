import JabinWang.ParticleDual

/-!
# Summing entropy bounds with independent dual tests
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal

/-- Each dual problem has a zero test, and any uniform real bound on its
objective controls the extended-real value. Simultaneous tests therefore
control the sum of the values, with no need for maximizing tests. -/
theorem sum_dual_le {ι U : Type*} (s : Finset ι) (g : ι → U → ℝ)
    (F : ι → ℝ≥0∞) (u₀ : U) (hz : ∀ i, g i u₀ = 0)
    (hdual : ∀ i B, (∀ u, g i u ≤ B) → F i ≤ ENNReal.ofReal B)
    (B : ℝ) (hb : ∀ u : ι → U, ∑ i ∈ s, g i (u i) ≤ B) :
    ∑ i ∈ s, F i ≤ ENNReal.ofReal B := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty => simp
  | @insert i s hi ih =>
    have hs (u : U) (v : ι → U) : ∑ j ∈ s, g j (v j) ≤ B - g i u := by
      have hh := hb (Function.update v i u)
      rw [sum_insert hi,Function.update_self] at hh
      refine (le_sub_iff_add_le').mpr ?_
      refine le_trans (add_le_add le_rfl (le_of_eq ?_)) hh
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    have h0 (u : U) : 0 ≤ B - g i u := by simpa [hz] using hs u (fun _ => u₀)
    have hsum := ih B (by simpa only [hz,sub_zero] using hs u₀)
    let R := (∑ j ∈ s, F j).toReal
    have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum
    have hl (u) : R ≤ B - g i u :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ih _ (hs u))).trans_eq
        (ENNReal.toReal_ofReal (h0 u))
    have hu (u) : g i u ≤ B - R := by linarith only [hl u]
    have hr : 0 ≤ B - R := (hz i).symm.trans_le (hu u₀)
    rw [sum_insert hi]
    refine (add_le_add (hdual i _ hu) le_rfl).trans_eq ?_
    change ENNReal.ofReal (B - R) + ∑ j ∈ s, F j = _
    calc
      _ = ENNReal.ofReal (B - R) + ENNReal.ofReal R := by rw [show ENNReal.ofReal R = _ from
        ENNReal.ofReal_toReal ht]
      _ = _ := by rw [← ENNReal.ofReal_add hr ENNReal.toReal_nonneg,sub_add_cancel]

end JabinWang
