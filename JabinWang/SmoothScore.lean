import JabinWang.TorusSlope
import JabinWang.DelortEnvelope
import JabinWang.SmoothDistribution

/-!
# Both moment conditions for a positive periodic smooth reference

The common coefficient can use the suprema of the first and second
logarithmic derivatives when no finer moment information is given.
-/

namespace JabinWang
open MeasureTheory Finset Real

variable {d : ℕ} {r : Cell d → ℝ}

theorem PeriodicTest.family_bound {ι : Type*} [Fintype ι] {φ : ι → Cell d → ℝ}
    (h : ∀ i, PeriodicTest (φ i)) : ∃ C, 0 ≤ C ∧ ∀ i x, |φ i x| ≤ C := by
  choose B hB using fun i => (h i).bounded
  exact ⟨∑ i, |B i|, sum_nonneg (fun _ _ => abs_nonneg _), fun i x =>
    (hB i x).trans ((le_abs_self _).trans (single_le_sum (fun j _ => abs_nonneg (B j))
      (mem_univ i)))⟩

namespace Inviscid

noncomputable def logScore (r : Cell d → ℝ) (j : Fin d) : Cell d → ℝ :=
  cellPartial j (fun x => Real.log (r x))

theorem log_test (hr : PeriodicTest r) (hp : ∀ x, 0 < r x) :
    PeriodicTest (fun x => log (r x)) :=
  ⟨hr.1.log fun x => (hp x).ne', fun b x => congrArg log (hr.2 b x)⟩

theorem logScore_eq (hr : PeriodicTest r) (hp : ∀ x, 0 < r x) (j : Fin d) (x : Cell d) :
    logScore r j x = cellPartial j r x / r x := by
  unfold logScore cellPartial
  rw [fderiv.log (hr.1.differentiable (by simp) x) (hp x).ne',
    ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem smooth_slice (hr : PeriodicTest r) (hp : ∀ x, 0 < r x)
    (hm : (∫ x, r x ∂torusVolume d) = 1) : ScoreSlice r (logScore r) := by
  have he : (fun j x => r x * logScore r j x) = fun j => cellPartial j r := by
    funext j x
    rw [logScore_eq hr hp, mul_div_cancel₀ _ (hp x).ne']
  refine ⟨hr.1.continuous.measurable, fun x => (hp x).le, hm,
    fun j => ((log_test hr hp).partial j).1.continuous.measurable, he.symm ▸ hr.w11,
    hr.bounded, ?_⟩
  obtain ⟨C, _, hC⟩ := PeriodicTest.family_bound hr.partial
  exact ⟨C, fun j x => (congrArg (fun f => |f j x|) he).le.trans (hC j x)⟩

theorem smooth_moments (hr : PeriodicTest r) (hp : ∀ x, 0 < r x)
    (hm : (∫ x, r x ∂torusVolume d) = 1) :
    ∃ B, 0 ≤ B ∧ ScoreGrowth (FirstOrder.law r) (logScore r) B ∧
      SlopeGrowth (FirstOrder.law r) (logScore r) B := by
  have h := smooth_slice hr hp hm
  have hs (j) : PeriodicTest (logScore r j) := (log_test hr hp).partial j
  obtain ⟨C, hC, hc⟩ := PeriodicTest.family_bound hs
  obtain ⟨H, hH, hh⟩ := PeriodicTest.family_bound
    (fun k : Fin d × Fin d => (hs k.2).partial k.1)
  have ht := add_nonneg hC hH
  exact ⟨d * (C + H), by positivity, h.growth ht fun j x =>
    (hc j x).trans (le_add_of_nonneg_right hH), h.slope hs ht fun i j x =>
    (hh (i, j) x).trans (le_add_of_nonneg_left hC)⟩

end Inviscid
end JabinWang
