import JabinWang.InviscidQuotient
import JabinWang.RelativePaths

/-!
# Bounds for the density, logarithm and spatial score on one time slice
-/

namespace JabinWang
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology


namespace BoundedObservable

variable {X : Type*} [MeasurableSpace X] {p q : X → ℝ} {c : ℝ}

theorem sub (hp : BoundedObservable p) (hq : BoundedObservable q) :
    BoundedObservable (fun x => p x - q x) := by
  obtain ⟨C,hc⟩ := hp.bounded
  obtain ⟨B,hb⟩ := hq.bounded
  exact ⟨hp.measurable.sub hq.measurable,C+B,fun x =>
    (abs_sub _ _).trans (add_le_add (hc x) (hb x))⟩

theorem mul (hp : BoundedObservable p) (hq : BoundedObservable q) :
    BoundedObservable (fun x => p x * q x) := by
  obtain ⟨C,hc⟩ := hp.bounded
  obtain ⟨B,hb⟩ := hq.bounded
  refine ⟨hp.measurable.mul hq.measurable,C*B,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hc x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (hc x))

theorem div (hp : BoundedObservable p) (hq : BoundedObservable q)
    (hc : 0 < c) (hl : ∀ x, c ≤ q x) :
    BoundedObservable (fun x => p x / q x) := by
  obtain ⟨B,hb⟩ := hp.bounded
  exact ⟨hp.measurable.div hq.measurable,B / c, fun x =>
    Inviscid.quotient_bound hc (hl x) (hb x)⟩

theorem norm (hp : BoundedObservable p) : BoundedObservable (fun x => |p x|) := by
  obtain ⟨C,hc⟩ := hp.bounded
  exact ⟨hp.measurable.abs,C,fun x => (abs_abs _).trans_le (hc x)⟩

theorem constant (z : ℝ) : BoundedObservable (fun _ : X => z) :=
  ⟨measurable_const,|z|,fun _ => le_rfl⟩

end BoundedObservable

namespace RelativeFlow

variable {d : ℕ} {c b C G : ℝ} {p q : Cell d → ℝ} {P Q : Fin d → Cell d → ℝ}

/-- Periodic probability density with a bounded weak gradient. -/
structure State (p : Cell d → ℝ) (P : Fin d → Cell d → ℝ) (c C : ℝ) : Prop
    extends Inviscid.RegularSlice p P c C where
  positive : 0 < c
  upper : ∀ x, |p x| ≤ C
  mass : ∫ x, p x ∂torusVolume d = 1

noncomputable def score (p : Cell d → ℝ) (P : Fin d → Cell d → ℝ) (j : Fin d)
    (x : Cell d) : ℝ := P j x / p x

noncomputable def gap (p q : Cell d → ℝ) (P Q : Fin d → Cell d → ℝ) (j : Fin d)
    (x : Cell d) : ℝ := score p P j x - score q Q j x

namespace State

theorem pos (hp : State p P c C) (x) : 0 < p x := hp.positive.trans_le (hp.lower x)

theorem nonneg (hp : State p P c C) : 0 ≤ C :=
  (abs_nonneg _).trans (hp.upper 0)

theorem value (hp : State p P c C) : BoundedObservable p :=
  ⟨hp.continuous.measurable,C,hp.upper⟩

theorem grad (hp : State p P c C) (j : Fin d) : BoundedObservable (P j) :=
  ⟨hp.measurable j,C,hp.bound j⟩

theorem score_bound (hp : State p P c C) (j x) :
    |score p P j x| ≤ C / c :=
  Inviscid.quotient_bound hp.positive (hp.lower x) (hp.bound j x)

theorem score_obs (hp : State p P c C) (j : Fin d) :
    BoundedObservable (score p P j) :=
  (hp.grad j).div hp.value hp.positive hp.lower

theorem gap_obs (hp : State p P c C) (hq : State q Q b G) (j : Fin d) :
    BoundedObservable (gap p q P Q j) :=
  (hp.score_obs j).sub (hq.score_obs j)

theorem logDensity (hp : State p P c C) : LogDensity (torusVolume d) p := by
  refine ⟨hp.pos,hp.continuous.measurable,hp.mass,max (-log c) (log C),fun x => ?_⟩
  rw [Real.norm_eq_abs,abs_le,neg_le]
  exact ⟨(neg_le_neg (log_le_log hp.positive (hp.lower x))).trans (le_max_left _ _),
    (log_le_log (hp.pos x) ((le_abs_self _).trans (hp.upper x))).trans (le_max_right _ _)⟩

end State
end RelativeFlow

end JabinWang
