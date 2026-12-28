import JabinWang.EnergyStaircase
import JabinWang.PeriodicParts

/-!
# Quadratic pairing down to the weak critical exponent
-/

namespace JabinWang

open MeasureTheory Real Set Filter Finset
open scoped ENNReal Topology

noncomputable section

namespace EnergyTest

open Level

variable {d : ℕ} {φ k : Cell d → ℝ} {p q r a b A B C : ℝ}

theorem mesh_estimate (h : WeakTail (torusVolume d) r k B)
    (hp : Real.HolderConjugate r p)
    (hd : 1 < d) (hr : (d:ℝ)/2 ≤ r) (hφ : PeriodicTest φ)
    (hb : ∀ t, |deriv step t| ≤ C) (ha : 0 < a) :
    (∫ x, |k x| * φ x ^ 2 ∂torusVolume d) ≤ a ^ 2 * (∫ x, |k x| ∂torusVolume d) +
      4 * (p * B * (2 * a ^ 2 + 2 * fee d p * ((2 + C ^ 2) * cost φ))) := by
  obtain ⟨n,hn⟩ := exists_scale ha hφ
  have hi := (h.integrable hp.lt).abs
  have ht (j) (_ : j ∈ range n) := (term_integral h hp hφ (scale a j)).1
  have hu := integral_mono ((square_test hφ).integrable_mul_right hi)
    ((hi.const_mul (a ^ 2)).add ((integrable_finset_sum _ ht).const_mul 4))
    (fun x => majorant k φ x ha n (hn x))
  simp only [Pi.add_apply] at hu
  rw [integral_add (hi.const_mul (a ^ 2)) ((integrable_finset_sum _ ht).const_mul 4),
    integral_const_mul,integral_const_mul,integral_finset_sum _ ht] at hu
  refine hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine (sum_le_sum (s := range n) fun j _ => (term_integral h hp hφ (scale a j)).2).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (weight_sum hp hd hr hφ ha hb n) (mul_nonneg hp.symm.pos.le h.pos.le)

def constant (d : ℕ) (p B C : ℝ) := 4 * (p * B * (2 * fee d p * (2 + C ^ 2)))

theorem pairing (h : WeakTail (torusVolume d) r k B)
    (hp : Real.HolderConjugate r p)
    (hd : 1 < d) (hr : (d:ℝ)/2 ≤ r) (hφ : PeriodicTest φ)
    (hb : ∀ t, |deriv step t| ≤ C) :
    (∫ x, |k x| * φ x ^ 2 ∂torusVolume d) ≤ constant d p B C * cost φ := by
  let F := fun a : ℝ => a ^ 2 * (∫ x, |k x| ∂torusVolume d) +
    4 * (p * B * (2 * a ^ 2 + 2 * fee d p * ((2 + C ^ 2) * cost φ)))
  have ht : Continuous F := by unfold F; fun_prop
  have hl : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := ht.continuousWithinAt
  have he : (∫ x, |k x| * φ x ^ 2 ∂torusVolume d) ≤ F 0 :=
    ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun _ ha => mesh_estimate h hp hd hr hφ hb ha)
  exact he.trans_eq (by unfold F constant; ring)

end EnergyTest

end

end JabinWang
