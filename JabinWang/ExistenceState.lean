import JabinWang.ExistenceCost
import JabinWang.ExistenceWeak

/-!
# Densities, signed fields and finite entropy production

The field is indexed by scalar coordinates. During compactness
the density may have any finite mass. Both the probability condition
and the gradient identity will be imposed by linear tests.
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type*}

structure State (μ : Measure Ω) (J : Type*) where
  p : Ω → ℝ
  w : J → Ω → ℝ
  nonneg : ∀ x, 0 ≤ p x
  measurable : Measurable p
  field : ∀ j, Measurable (w j)
  mass : Integrable p μ
  current : ∀ j, Integrable (w j) μ

namespace State

variable (u : State μ J)

noncomputable def H (x : Ω) := entropy (u.p x)
noncomputable def I (j : J) (x : Ω) := action (u.p x) (u.w j x)

theorem H_nonneg (x : Ω) : 0 ≤ u.H x := entropy_nonneg (u.nonneg x)

theorem I_nonneg (j : J) (x : Ω) : 0 ≤ u.I j x := action_nonneg (u.nonneg x) _

theorem H_measurable : Measurable u.H :=
  ((u.measurable.mul u.measurable.log).sub u.measurable).add_const _

theorem I_measurable (j : J) : Measurable (u.I j) :=
  ((u.field j).pow_const 2).div u.measurable

structure FiniteCost : Prop where
  entropy : Integrable u.H μ
  action : ∀ j, Integrable (u.I j) μ
  vacuum : ∀ j, ∀ᵐ x ∂μ, u.p x = 0 → u.w j x = 0

noncomputable def mix (v : State μ J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : State μ J where
  p x := a * u.p x + b * v.p x
  w j x := a * u.w j x + b * v.w j x
  nonneg x := add_nonneg (mul_nonneg ha (u.nonneg x)) (mul_nonneg hb (v.nonneg x))
  measurable := (u.measurable.const_mul _).add (v.measurable.const_mul _)
  field j := ((u.field j).const_mul _).add ((v.field j).const_mul _)
  mass := (u.mass.const_mul _).add (v.mass.const_mul _)
  current j := ((u.current j).const_mul _).add ((v.current j).const_mul _)

end State

structure Trial (μ : Measure Ω) (J : Type*) extends State μ J where
  positive : ∀ x, 0 < p x
  entropy : Integrable toState.H μ
  action : ∀ j, Integrable (toState.I j) μ

namespace Trial

variable (u v : Trial μ J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)

theorem finite : u.toState.FiniteCost :=
  ⟨u.entropy, u.action, fun _ => ae_of_all _ fun x hx => ((u.positive x).ne' hx).elim⟩

theorem mix_entropy (hab : a + b = 1) (x : Ω) :
    (u.toState.mix v.toState ha hb).H x ≤ a * u.H x + b * v.H x :=
  entropy_mix (u.positive x) (v.positive x) ha hb hab

theorem mix_action (j : J) (x : Ω) :
    (u.toState.mix v.toState ha hb).I j x ≤ a * u.I j x + b * v.I j x :=
  action_mix (u.positive x) (v.positive x) ha hb _ _

noncomputable def mix (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : Trial μ J where
  toState := u.toState.mix v.toState ha hb
  positive x := by
    change 0 < a * u.p x + b * v.p x
    rcases ha.eq_or_lt with hz | ht
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (u.nonneg x)) (mul_pos hb' (v.positive x))
    exact add_pos_of_pos_of_nonneg (mul_pos ht (u.positive x)) (mul_nonneg hb (v.nonneg x))
  entropy := by
    let z := u.toState.mix v.toState ha hb
    refine ((u.entropy.const_mul a).add (v.entropy.const_mul b)).mono'
      z.H_measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact (Real.norm_of_nonneg (z.H_nonneg x)).le.trans (mix_entropy u v ha hb hab x)
  action j := by
    let z := u.toState.mix v.toState ha hb
    refine (((u.action j).const_mul a).add ((v.action j).const_mul b)).mono'
      (z.I_measurable j).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact (Real.norm_of_nonneg (z.I_nonneg j x)).le.trans (mix_action u v ha hb j x)

end Trial

structure Converges (μ : Measure Ω) (l : Filter ι) (u : ι → State μ J) (q : State μ J) : Prop where
  density : Weak μ l (fun i => (u i).p) q.p
  field : ∀ j, Weak μ l (fun i => (u i).w j) (q.w j)

end JabinWang.Existence
