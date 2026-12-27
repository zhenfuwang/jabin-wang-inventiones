import JabinWang.LorentzDistribution
import JabinWang.LevelCosts
import JabinWang.TorusPoincare

/-!
# The endpoint pairing estimate in Proposition 2

Control each term of a finite staircase using the distribution-function
estimate and the grid bound on a smooth test. The total variation of
all the cutoffs is bounded uniformly in the mesh and the number of
levels. Letting the mesh tend to zero gives the endpoint estimate.
-/

namespace JabinWang.LorentzBound
open MeasureTheory Real Finset Set Filter Level
open scoped Topology

variable {d : ℕ} {f φ : Cell d → ℝ} {B q a C : ℝ}

private theorem stair_estimate (h : LorentzBound (torusVolume d) d f B)
    (hq : Real.HolderConjugate (d : ℝ) q) (hφ : PeriodicTest φ) (ha : 0 < a) (k : ℕ) :
    Integrable (fun x => |f x| * stair a k (φ x)) (torusVolume d) ∧
    (∫ x, |f x| * stair a k (φ x) ∂torusVolume d) ≤
      q * B * ((∫ x, |(band a k ∘ φ) x| ∂torusVolume d) +
        testVariation (band a k ∘ φ)) := by
  let S := {x | ((k : ℝ) + 1) * a ≤ |φ x|}
  have hm : MeasurableSet S := measurableSet_le measurable_const hφ.1.continuous.abs.measurable
  have he : (fun x => |f x| * stair a k (φ x)) = S.indicator (fun x => a * |f x|) := by
    funext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, stair, if_pos (show ((k : ℝ) + 1) * a ≤ |φ x| from hx), mul_comm]
    rw [Set.indicator_of_notMem hx, stair, if_neg (show ¬ ((k : ℝ) + 1) * a ≤ |φ x| from hx), mul_zero]
  have hi := (h.integrable (by exact_mod_cast hq.lt)).abs
  rw [he, integral_indicator hm, integral_const_mul]
  refine ⟨(hi.const_mul _).indicator hm, ?_⟩
  have hlev := (band_test hφ a k).level_cost hq hm ha.le fun x hx => by
    rw [Function.comp_apply, band_large ha hx, abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left (h.setIntegral_le hq S) ha.le).trans
    ((mul_left_comm a (q * B) _).le.trans
      (mul_le_mul_of_nonneg_left hlev (mul_nonneg hq.symm.pos.le h.pos.le)))

private theorem mesh_estimate (h : LorentzBound (torusVolume d) d f B)
    (hq : Real.HolderConjugate (d : ℝ) q) (hφ : PeriodicTest φ)
    (hC : 0 ≤ C) (hb : ∀ t, |deriv step t| ≤ C) (ha : 0 < a) :
    (∫ x, |f x * φ x| ∂torusVolume d) ≤
      a * (∫ x, |f x| ∂torusVolume d) + q * B *
        (((∫ x, |φ x| ∂torusVolume d) + a) + C * testVariation φ) := by
  obtain ⟨M, hM⟩ := hφ.bounded
  obtain ⟨n, hn⟩ := exists_nat_ge (M / a)
  have hx (x) : |φ x| ≤ (n : ℝ) * a := (hM x).trans ((div_le_iff₀ ha).mp hn)
  have hi := h.integrable (by exact_mod_cast hq.lt)
  have he := h.stair_estimate hq hφ ha
  have hu (k : ℕ) (_ : k ∈ range n) := (he k).1
  have hle : (∫ x, |f x * φ x| ∂torusVolume d) ≤
      ∫ x, a * |f x| + ∑ k ∈ range n, |f x| * stair a k (φ x) ∂torusVolume d := by
    apply integral_mono (hφ.integrable_mul_right hi).abs
      ((hi.abs.const_mul a).add (integrable_finset_sum _ hu))
    intro x
    change |f x * φ x| ≤ a * |f x| + ∑ k ∈ range n, |f x| * stair a k (φ x)
    rw [abs_mul, ← mul_sum, mul_comm a, ← mul_add]
    exact mul_le_mul_of_nonneg_left (stair_sum ha (hx x)) (abs_nonneg _)
  rw [integral_add (hi.abs.const_mul a) (integrable_finset_sum _ hu),
    integral_const_mul, integral_finset_sum _ hu] at hle
  refine hle.trans (add_le_add_left ?_ _)
  refine le_trans (sum_le_sum (fun k _ => (he k).2)) ?_
  rw [← mul_sum, sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (band_integrals hφ ha n)
    (band_variations hφ ha hC hb n)) (mul_nonneg hq.symm.pos.le h.pos.le)

theorem pairing (h : LorentzBound (torusVolume d) d f B)
    (hq : Real.HolderConjugate (d : ℝ) q) (hφ : PeriodicTest φ)
    (hC : 0 ≤ C) (hb : ∀ t, |deriv step t| ≤ C) :
    (∫ x, |f x * φ x| ∂torusVolume d) ≤
      q * B * ((∫ x, |φ x| ∂torusVolume d) + C * testVariation φ) := by
  let F := fun a : ℝ => a * (∫ x, |f x| ∂torusVolume d) + q * B *
    (((∫ x, |φ x| ∂torusVolume d) + a) + C * testVariation φ)
  have ht : Continuous F := by unfold F; fun_prop
  have hl : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := ht.continuousWithinAt
  have he : (∫ x, |f x * φ x| ∂torusVolume d) ≤ F 0 :=
    ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun _ ha => h.mesh_estimate hq hφ hC hb ha)
  simpa only [F, zero_mul, zero_add, add_zero] using he

theorem centered_pairing (h : LorentzBound (torusVolume d) d f B)
    (hq : Real.HolderConjugate (d : ℝ) q) (hφ : PeriodicTest φ)
    (hC : 0 ≤ C) (hb : ∀ t, |deriv step t| ≤ C) :
    |∫ x, f x * cellCenter φ x ∂torusVolume d| ≤ q * B * (2 + C) * testVariation φ := by
  have hB := norm_integral_le_integral_norm (μ := torusVolume d) (fun x => f x * cellCenter φ x)
  simp only [Real.norm_eq_abs] at hB
  refine hB.trans ((h.pairing hq hφ.center hC hb).trans ?_)
  rw [hφ.center_variation, mul_assoc (q * B), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hφ.poincare _)
    (mul_nonneg hq.symm.pos.le h.pos.le)

end JabinWang.LorentzBound
