import JabinWang.DelortSlice
import JabinWang.DyadicGradient

/-!
# Periodic Lipschitz tests on the quotient

Nearest integer translates realize the quotient distance. A uniform
bound on the partial derivatives therefore controls the one-sided
slope used in the odd case of (45).
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {f : Cell d → ℝ} {B : ℝ}

theorem torus_nearest (x z : Cell d) :
    ∃ b : Fin d → ℤ, dist x (z + fun j => (b j : ℝ)) ≤ ‖torusPoint (x - z)‖ := by
  refine ⟨fun j => round (x j - z j), (dist_pi_le_iff (norm_nonneg _)).mpr fun j => ?_⟩
  refine le_trans ?_ (norm_le_pi_norm (torusPoint (x - z)) j)
  change dist (x j) (z j + ↑(round (x j - z j))) ≤ ‖((x j - z j : ℝ) : UnitAddCircle)‖
  rw [UnitAddCircle.norm_eq, Real.dist_eq, ← sub_sub]

theorem torus_slope (hp : ∀ b : Fin d → ℤ, Function.Periodic f (fun j => (b j : ℝ)))
    (hB : 0 ≤ B) (hl : ∀ x y, dist (f x) (f y) ≤ B * dist x y) (x z : Cell d) :
    |f x - f z| ≤ B * ‖torusPoint (x - z)‖ := by
  obtain ⟨b, hb⟩ := torus_nearest x z
  have ht := (hl x _).trans (mul_le_mul_of_nonneg_left hb hB)
  rwa [hp b z, Real.dist_eq] at ht

theorem PeriodicTest.slope (h : PeriodicTest f)
    (hB : 0 ≤ B) (hb : ∀ j x, |cellPartial j f x| ≤ B) (x z : Cell d) :
    |f x - f z| ≤ d * B * ‖torusPoint (x - z)‖ :=
  torus_slope h.2 (by positivity) (lipschitz_of_partials hB h.1 hb) x z

theorem LpGrowth.of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} (hm : Measurable g) (hB : 0 ≤ B) (hb : ∀ x, |g x| ≤ B) :
    LpGrowth μ g B := by
  intro n hn
  have ht : MemLp (fun _ : X => B) (n : ℝ≥0∞) μ := memLp_const B
  have he := eLpNorm_mono (μ := μ) (p := (n : ℝ≥0∞)) (f := g) (g := fun _ => B)
    (fun x => (hb x).trans (Real.le_norm_self _))
  refine ⟨⟨hm.aestronglyMeasurable, he.trans_lt ht.2⟩, (ENNReal.toReal_mono ht.2.ne he).trans ?_⟩
  have hn' : 1 ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  rw [eLpNorm_const _ (one_pos.trans_le hn').ne' (NeZero.ne μ), measure_univ,
    ENNReal.one_rpow, mul_one, toReal_enorm, Real.norm_of_nonneg hB]
  exact le_mul_of_one_le_left hB (by exact_mod_cast hn)

namespace Inviscid
open FirstOrder

variable {r : Cell d → ℝ} {s : Fin d → Cell d → ℝ}

theorem ScoreSlice.slope (hr : ScoreSlice r s) (hs : ∀ j, PeriodicTest (s j))
    (hB : 0 ≤ B) (hb : ∀ i j x, |cellPartial i (s j) x| ≤ B) :
    SlopeGrowth (law r) s (d * B) := by
  haveI := hr.probability
  have hn : 0 ≤ d * B := by positivity
  exact ⟨fun _ => d * B, fun _ => hn, ae_of_all _ fun x z j =>
    (hs j).slope hB (fun i => hb i j) x z, LpGrowth.of_bound measurable_const hn
      (fun _ => (abs_of_nonneg hn).le)⟩

theorem ScoreSlice.growth (hr : ScoreSlice r s) (hB : 0 ≤ B)
    (hb : ∀ j x, |s j x| ≤ B) : ScoreGrowth (law r) s (d * B) := by
  haveI := hr.probability
  refine LpGrowth.of_bound (Finset.measurable_sum _ fun j _ => continuous_abs.measurable.comp (hr.score_meas j)) (by positivity) (fun x => ?_)
  rw [abs_of_nonneg (by positivity)]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j x)

end Inviscid
end JabinWang
