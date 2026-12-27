import JabinWang.LipschitzPartial
import JabinWang.MorreyLargeBalls
import JabinWang.MorreyCover

/-!
# Weak type (1,1) for the full centered maximal operator on the torus

The small-ball estimate uses a disjoint covering. Large balls are
controlled by the total mass in a single cell. The use of outer
measure makes this argument independent of the measurability of a
supremum over real radii.
-/

namespace JabinWang.Morrey
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

variable {d : ℕ} {F : Cell d → ℝ} {A : ℝ}

theorem centered_weak_one
    (hp : ∀ b : Fin d → ℤ, Function.Periodic F (fun j => (b j : ℝ)))
    (hi : Integrable F (torusVolume d)) (ha : 0 < A) :
    (torusVolume d).real {x | ENNReal.ofReal A < centeredMaximal F x} ≤
      44^d * (∫ y, |F y| ∂torusVolume d) / A := by
  let S := {x | ENNReal.ofReal A < centeredMaximal F x}
  let I := ∫ y, |F y| ∂torusVolume d
  have hn : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  rcases le_or_gt A (2^d * I) with hb | hb
  · refine ((measureReal_mono (subset_univ _)).trans_eq (measureReal_univ_eq_one
      (μ := torusVolume d))).trans ?_
    exact (one_le_div ha).mpr (hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) d) hn))
  have hp' (b : Fin d → ℤ) :
      Function.Periodic (fun y => |F y|) (fun j => (b j : ℝ)) :=
    fun y => congrArg (|·|) (hp b y)
  have hv := (periodic_locallyIntegrable hp' hi.abs).integrableOn_isCompact
    (isCompact_closedBall (0 : Cell d) 5)
  let T := S ∩ {x | ‖x‖ ≤ 1}
  have he : T =ᵐ[torusVolume d] S := by
    filter_upwards [ae_cell_norm_le d] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h,hx⟩⟩
  have hw (x) (hx : x ∈ T) : ∃ r ∈ Ioc (0 : ℝ) 1,
      (A * 8^d) * r ^ d ≤ ∫ y in closedBall x (4*r), |F y| := by
    obtain ⟨r,hr,hu⟩ := centered_average_witness (F := F) ha hx.1
    have hr' : r < 4 := by
      by_contra! hge
      have h := large_average hp hi hx.2 hge
      rw [centeredAverage, centered_volume x hr.le, div_le_iff₀ (by positivity)] at h
      exact (hu.trans_le h).not_ge (mul_le_mul_of_nonneg_right hb.le (by positivity))
    refine ⟨r / 4, ⟨by positivity, by linarith⟩, ?_⟩
    rw [mul_div_cancel₀ _ (show (4:ℝ) ≠ 0 by norm_num), mul_assoc, ← mul_pow,
      show 8 * (r / 4) = 2*r by ring]
    exact hu.le
  rw [← measureReal_congr he]
  refine (cover_estimate (fun y => abs_nonneg (F y)) hv (by positivity) hw).trans ?_
  refine (mul_le_mul_of_nonneg_left (enlarged_cost hp' hi.abs (fun _ => abs_nonneg _))
    (by positivity : 0 ≤ (32 : ℝ)^d / (A * 8^d))).trans_eq ?_
  rw [div_mul_eq_mul_div, ← mul_assoc, ← mul_pow, div_eq_div_iff (by positivity) ha.ne']
  rw [show (32 : ℝ) * 11 = 44 * 8 by norm_num, mul_pow]
  ring

theorem centered_finite
    (hp : ∀ b : Fin d → ℤ, Function.Periodic F (fun j => (b j : ℝ)))
    (hi : Integrable F (torusVolume d)) :
    ∀ᵐ x ∂torusVolume d, centeredMaximal F x ≠ ∞ := by
  have ht : Tendsto (fun a : ℝ => 44^d * (∫ y, |F y| ∂torusVolume d) / a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he : (torusVolume d).real {x | centeredMaximal F x = ∞} ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact (measureReal_mono fun x hx => show ENNReal.ofReal a < centeredMaximal F x from
      ENNReal.ofReal_lt_top.trans_eq (Eq.symm hx)).trans (centered_weak_one hp hi ha)
  have hn := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm he measureReal_nonneg)
  simpa only [ae_iff, not_not] using hn

end JabinWang.Morrey
