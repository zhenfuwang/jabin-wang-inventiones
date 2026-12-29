import JabinWang.JFA.CubeEntropy
import JabinWang.JFA.WeakScore

/-!
# A random volume-preserving transport step

The inverse identity only needs to hold almost everywhere. This allows a
choice of representatives on half-open cells in the periodic case.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {Y J : Type*} [MeasurableSpace Y] {m : Measure Y} {p g : Y → ℝ}

/-- One volume-preserving map with a measurable inverse modulo null sets. -/
structure Shuffle (m : Measure Y) where
  fwd : Y → Y
  back : Y → Y
  mp : MeasurePreserving fwd m m
  rev : Measurable back
  cancel : ∀ᵐ y ∂m, back (fwd y) = y

namespace Shuffle
variable (S : Shuffle m)

def thenMap (T : Shuffle m) : Shuffle m where
  fwd := T.fwd ∘ S.fwd
  back := S.back ∘ T.back
  mp := T.mp.comp S.mp
  rev := S.rev.comp T.rev
  cancel := by
    filter_upwards [S.cancel, S.mp.quasiMeasurePreserving.ae T.cancel] with y hy hz
    simp only [Function.comp_apply, hz, hy]

theorem inverse : MeasurePreserving S.back m m := by
  refine ⟨S.rev, ?_⟩
  calc
    _ = Measure.map S.back (Measure.map S.fwd m) := by rw [S.mp.map_eq]
    _ = Measure.map id m := (Measure.map_map S.rev S.mp.measurable).trans (Measure.map_congr S.cancel)
    _ = _ := Measure.map_id

theorem pull (hg : Measurable g) : (∫ y, g (S.back y) ∂m) = ∫ y, g y ∂m := by
  have h := integral_map (μ := m) S.rev.aemeasurable (f := g) hg.aestronglyMeasurable
  rw [S.inverse.map_eq] at h
  exact h.symm

theorem change (hp : Measurable p) (hg : Measurable g) :
    (∫ y, p (S.back y) * g y ∂m) = ∫ y, p y * g (S.fwd y) ∂m := by
  have h := integral_map (μ := m) S.mp.measurable.aemeasurable
    (f := fun y => p (S.back y) * g y) ((hp.comp S.rev).mul hg).aestronglyMeasurable
  rw [S.mp.map_eq] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [S.cancel] with y hy
  simp only [hy]

theorem weighted (hp : Measurable p) (hg : Measurable g) :
    Integrable (fun y => p (S.back y) * g y) m ↔ Integrable (fun y => p y * g (S.fwd y)) m := by
  refine (S.mp.integrable_comp ((hp.comp S.rev).mul hg).aestronglyMeasurable).symm.trans
    (integrable_congr ?_)
  filter_upwards [S.cancel] with y hy
  simp only [Function.comp_apply,hy]

end Shuffle

variable [Fintype J] [DecidableEq J] (S : (J → Bool) → Shuffle m)

def advance (p : Y → ℝ) (y : Y) : ℝ := 𝔼 ω, p ((S ω).back y)

def current (r : ℝ) (p : Y → ℝ) (j : J) (y : Y) : ℝ :=
  -signedMean (fun ω => p ((S ω).back y)) j / r

theorem density (hp : Density m p) : Density m (advance S p) where
  nonneg y := Finset.expect_nonneg fun ω _ => hp.nonneg _
  measurable := measurable_avg (f := fun ω => p ∘ (S ω).back) fun ω => hp.measurable.comp (S ω).rev
  mass := by
    unfold advance
    rw [integral_avg (f := fun ω y => p ((S ω).back y))
      (fun ω => (S ω).inverse.integrable_comp_of_integrable hp.integrable)]
    simp only [fun ω => (S ω).pull hp.measurable, hp.mass, Fintype.expect_const]

theorem advance_integral (hp : Density m p) (hg : Measurable g)
    (hi : ∀ ω, Integrable (fun y => p y * g ((S ω).fwd y)) m) :
    Integrable (fun y => advance S p y * g y) m ∧
    (∫ y, advance S p y * g y ∂m) = ∫ y, p y * (𝔼 ω, g ((S ω).fwd y)) ∂m := by
  have h ω := ((S ω).weighted hp.measurable hg).mpr (hi ω)
  simp_rw [advance, Finset.expect_mul, Finset.mul_expect]
  refine ⟨integrable_avg h, ?_⟩
  rw [integral_avg h, integral_avg hi]
  exact Finset.expect_congr rfl fun ω _ => (S ω).change hp.measurable hg

theorem measurable_current (hp : Density m p) (r : ℝ) (j : J) : Measurable (current S r p j) :=
  (measurable_avg (f := fun ω y => p ((S ω).back y) * coin ω j)
    fun ω => (hp.measurable.comp (S ω).rev).mul_const _).neg.div_const _

theorem current_le (hp : Density m p) (r : ℝ) (j : J) (y : Y) :
    |current S r p j y| ≤ advance S p y / |r| := by
  rw [current,abs_div,abs_neg]
  exact div_le_div_of_nonneg_right (abs_signedMean_le (fun _ => hp.nonneg _) j) (abs_nonneg _)

theorem current_vacuum (hp : Density m p) (r : ℝ) (j : J) {y : Y}
    (hz : advance S p y = 0) : current S r p j y = 0 := by
  have h := current_le S hp r j y
  rw [hz,zero_div] at h
  exact abs_nonpos_iff.mp h

theorem integrable_current (hp : Density m p) (r : ℝ) (j : J) :
    Integrable (current S r p j) m :=
  ((density S hp).integrable.div_const |r|).mono' (measurable_current S hp r j).aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (current_le S hp r j y))

end
end JabinWang.JFA.Split
