import JabinWang.ScoreDensityDerivative
import JabinWang.TorusRegularity

/-!
# From integer moments to every real Sobolev exponent
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

/-- One common growth bound for all real exponents at least one. -/
theorem LpGrowth.real_exponent {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a : X → ℝ} (ha : LpGrowth μ a M)
    (hM : 0 ≤ M) (hp : 1 ≤ p) :
    MemLp a (ENNReal.ofReal p) μ ∧
    (eLpNorm a (ENNReal.ofReal p) μ).toReal ≤ p * (2 * M) := by
  let n := ⌈p⌉₊
  have hl : p ≤ (n:ℝ) := Nat.le_ceil _
  have hu : (n:ℝ) < p + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hp)
  have hn : 1 ≤ n := by exact_mod_cast hp.trans hl
  have he : ENNReal.ofReal p ≤ (n:ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal hl
  obtain ⟨hi,hb⟩ := ha n hn
  refine ⟨hi.mono_exponent he,(ENNReal.toReal_mono hi.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le he hi.aestronglyMeasurable)).trans (hb.trans ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp,hu]) hM

theorem CellLpAt.of_bound (hm : Measurable f)
    (hu : ∀ a : Fin d → ℤ, Function.Periodic f (fun i => (a i : ℝ)))
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂torusVolume d, |f x| ≤ B)
    (q : ℝ≥0∞) (h : B ≤ M) : CellLpAt f q M := by
  have hi := memLp_top_of_bound hm.aestronglyMeasurable B hb
  refine ⟨hm,hu,hi.mono_exponent le_top,le_trans ?_ h⟩
  exact ENNReal.toReal_le_of_le_ofReal hB (by
    simpa using eLpNorm_le_of_ae_bound (p := q) (f := f) hb)

theorem CellLpAt.of_growth (hm : Measurable f)
    (hu : ∀ a : Fin d → ℤ, Function.Periodic f (fun i => (a i : ℝ)))
    (hg : LpGrowth (torusVolume d) f L) (hL : 0 ≤ L) (hp : 1 ≤ p)
    (h : p * (2 * L) ≤ M) : CellLpAt f (ENNReal.ofReal p) M :=
  ⟨hm,hu,(hg.real_exponent hL hp).1,(hg.real_exponent hL hp).2.trans h⟩
end JabinWang
