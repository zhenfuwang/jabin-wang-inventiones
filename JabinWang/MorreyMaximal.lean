import JabinWang.MorreyPower
import JabinWang.MorreyPeriod
import JabinWang.MorreyCover
import JabinWang.EnvelopeMoments

/-!
# A distribution bound for the local costs in Lemma 5

The proof applies the covering estimate at each positive integer
multiple of d+1. This avoids taking a supremum over balls of
arbitrary radii. The constant stays uniform in the moment order.
-/

namespace JabinWang.Morrey
open MeasureTheory Metric Set
open scoped ENNReal

variable {d m : ℕ} {G : Cell d → ℝ} {B T : ℝ} {S : Set (Cell d)}

structure PeriodicGrowth (G : Cell d → ℝ) (B : ℝ) : Prop where
  periodic : ∀ b : Fin d → ℤ, Function.Periodic G (fun j => (b j : ℝ))
  nonneg : 0 ≤ B
  growth : LpGrowth (torusVolume d) G B

namespace PeriodicGrowth

theorem cost (h : PeriodicGrowth G B) (hm : 0 < m) :
    Integrable (fun x => |G x| ^ m) (torusVolume d) ∧
      (∫ x, |G x| ^ m ∂torusVolume d) ≤ (m * B) ^ m := by
  obtain ⟨hi,hb⟩ := h.growth m hm
  have hn : 0 ≤ ∫ x, |G x| ^ m ∂torusVolume d := integral_nonneg fun _ => by positivity
  refine ⟨by simpa only [Real.norm_eq_abs] using hi.integrable_norm_pow hm.ne', ?_⟩
  have he : (eLpNorm G m (torusVolume d)).toReal ^ m =
      ∫ x, |G x| ^ m ∂torusVolume d := by
    rw [hi.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hm.ne') (by simp),
      ENNReal.toReal_natCast]
    simp only [Real.rpow_natCast, Real.norm_eq_abs]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _), Real.rpow_inv_natCast_pow hn hm.ne']
  exact he.symm.le.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hb m)

theorem power_periodic (h : PeriodicGrowth G B) (m : ℕ) (b : Fin d → ℤ) :
    Function.Periodic (fun x => |G x| ^ m) (fun j => (b j : ℝ)) := by
  intro x
  simp only [h.periodic b x]

theorem local_power_integrable (h : PeriodicGrowth G B) (hm : 0 < m) :
    LocallyIntegrable (fun x => |G x| ^ m) volume :=
  periodic_locallyIntegrable (h.power_periodic m) (h.cost hm).1

noncomputable def coverFactor (d : ℕ) : ℝ := 32^d * 11^d

theorem coverFactor_one (d : ℕ) : 1 ≤ coverFactor d :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))

theorem distribution (h : PeriodicGrowth G B) (hm : 0 < m) (ht : 0 < T)
    (hs : ∀ x ∈ S, ∃ k, (8*T) ^ (d+1) * radius d k ^ d ≤ localCost G x k) :
    (torusVolume d).real S ≤ (coverFactor d * (((d+1)*m : ℕ) : ℝ) * B / T) ^ ((d+1)*m) := by
  let l := (d+1)*m
  have hl : 0 < l := Nat.mul_pos (Nat.succ_pos _) hm
  let F := fun y => |G y| ^ l
  have hn (x) : 0 ≤ F x := pow_nonneg (abs_nonneg _) _
  have hi := h.local_power_integrable hl
  have he := enlarged_cost (h.power_periodic l) (h.cost hl).1 hn
  have hw : ∀ x ∈ S, ∃ r ∈ Ioc (0 : ℝ) 1,
      T ^ l * r ^ d ≤ ∫ y in closedBall x (4*r), F y := by
    intro x hx
    obtain ⟨k,hk⟩ := hs x hx
    exact ⟨radius d k, ⟨radius_pos _ _, (radius_anti d (Nat.zero_le k)).trans_eq (radius_zero _)⟩,
      local_power hm ht.le (h.local_power_integrable (Nat.succ_pos _)) hi hk⟩
  have hu := cover_estimate hn (hi.integrableOn_isCompact (isCompact_closedBall _ _))
    (pow_pos ht l) hw
  refine hu.trans ((mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left (h.cost hl).2 (by positivity))) (by positivity)).trans ?_)
  change 32^d / T^l * (11^d * (l*B)^l) ≤ (coverFactor d * l * B / T)^l
  rw [div_mul_eq_mul_div, ← mul_assoc, div_pow, mul_assoc (coverFactor d), mul_pow (coverFactor d)]
  have hB := h.nonneg
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (coverFactor_one d) hl.ne') (show 0 ≤ (l * B) ^ l by positivity)) (by positivity)

end PeriodicGrowth
end JabinWang.Morrey
