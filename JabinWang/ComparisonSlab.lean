import JabinWang.ComparisonInequality
import JabinWang.ClosedScoreEvolution
import JabinWang.InviscidLogTest

/-!
# Common comparison data independent of the velocity action
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

/-- Time traces, Fisher information and the entropy defect can be
separated from the particle equation used for logarithmic testing. -/
structure Slab (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ) (τ t : ℝ) : Prop where
  particles : 0 < N
  positive : 0 < t
  viscosity : 0 < τ
  basis : Orthonormal ℝ e
  expansion : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|
  split : KernelSplit κ W U (4 * kernelNorm κ)
  field : BoundedDivergence F f e
  testing : ParticleTestingData q w e F t
  limit : ∃ ρ, JointLimit ρ q t
  finite : ∀ a ∈ Icc 0 t, DissipationAt q w e f κ τ a
  defect : EntropyDefect (entropyDefect q w f κ τ) t

namespace Slab

variable (h : Slab q w e F f κ W U τ t)
include h

theorem probability : ProbabilityData q t :=
  ⟨h.testing.measurable, ⟨ae_of_all _ (h.testing.nonneg 0),
    h.testing.mass 0 (left_mem_Icc.mpr h.positive.le)⟩,
    (ae_restrict_mem measurableSet_Icc).mono fun a ha =>
      ⟨ae_of_all _ (h.testing.nonneg a), h.testing.mass a ha⟩⟩

theorem current : Inviscid.FieldCurrent q F t := by
  unfold Inviscid.FieldCurrent
  rw [← restrict_Ico_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Ico).mono fun _ hs =>
    h.testing.current_before h.basis h.expansion h.field.measurable hs

theorem gradients (hs : s ∈ Icc 0 t) : GradientSlab q w e s :=
  ⟨Inviscid.probability_prefix h.probability hs.2, (h.finite s hs).fisher,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) h.testing.gradient⟩

theorem ceiling : ContinuousOn (entropyCeiling q w f κ τ) (Icc 0 t) :=
  h.testing.continuousOn_ceiling h.positive.le h.basis h.split h.field
    (h.finite t (right_mem_Icc.mpr h.positive.le)).fisher τ

theorem continuous (hr : TraceReference r t c) :
    ContinuousOn (curve q (entropyCeiling q w f κ τ) r) (Icc 0 t) := by
  obtain ⟨_, hl⟩ := h.limit
  exact curve_continuous h.positive hl h.ceiling hr

theorem endpoint (hr : TraceReference r t c) (a) (ha : a ∈ Icc 0 t) :
    EntropyEndpoint (Measure.pi fun _ => torusVolume d) (q a) (productDensity N (r a)) :=
  ⟨ae_of_all _ (h.testing.nonneg a), ae_of_all _ fun x => (hr.prod_pos ha x).le,
    ae_of_all _ fun x hx => ((hr.prod_pos ha x).ne' hx).elim, (h.finite a ha).entropy,
    (hr.log_product_bounded ha).weighted (integrable_of_integral_eq_one (h.testing.mass a ha))⟩

end Slab

end RoughReference

end JabinWang
