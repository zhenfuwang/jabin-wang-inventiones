import JabinWang.ComparisonInequality
import JabinWang.ClosedScoreEvolution
import JabinWang.InviscidLogTest

/-!
# Local comparison data extracted from Definition 2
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

/-- Work strictly before the terminal time. The frequency of the
trigonometric tests used to obtain the external current is independent
of the comparison profile. -/
structure Path (q : ℝ → (Fin N → Cell d) → ℝ)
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
  solution : UncenteredEntropySolution q w e F f W U τ t
  testing : ParticleTestingData q w e F t
  limit : ∃ ρ, JointLimit ρ q t
  finite : ∀ a ∈ Icc 0 t, DissipationAt q w e f κ τ a
  defect : EntropyDefect (entropyDefect q w f κ τ) t

namespace Path

theorem of_endpoint {T : ℝ} (hN : 0 < N) (ht : t ∈ Ioo 0 T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ τ T) :
    Path q w e F f κ (kernelMatrix hk hd) (kernelVector hk hd) τ t := by
  have hT := ht.1.trans ht.2
  have hi := h.version.initial_absolute.symm.trans_ne h0
  have he := e.orthonormal
  have hn := norm_le_sum_abs_inner_of_expansion he fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm
  have hs := kernelSplit_chosen hk hd
  have ha := (h.solution.interior hT hτ e hk hd hF.measurable hi).restrict
    ht.1.le ht.2 he hn hs hF.measurable
  have hu := (kernelEntropySolution_iff ht.1.le he hs).mp
    (ha.tested ht.1.le he hn hk hd hF.measurable)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
  obtain ⟨_, htr⟩ := h.traces
  have hdef := (h.absolute_balance hN hT hτ e hk hd hF h0).defect
  exact ⟨hN, ht.1, hτ, he, hn, hs, hF, hu, ha.interior.testing, ⟨ρ, htr.localLimit t ht⟩,
    fun a has => h.solution.finiteAt hi a (hsub has),
    hdef.initial, fun a has => hdef.nonneg a (hsub has), hdef.usc.mono hsub⟩

variable (h : Path q w e F f κ W U τ t)
include h

theorem probability : ProbabilityData q t :=
  ⟨h.solution.measurable, ⟨ae_of_all _ (h.solution.nonneg 0),
    h.solution.mass 0 (left_mem_Icc.mpr h.positive.le)⟩,
    (ae_restrict_mem measurableSet_Icc).mono fun a ha =>
      ⟨ae_of_all _ (h.solution.nonneg a), h.solution.mass a ha⟩⟩

theorem current : Inviscid.FieldCurrent q F t :=
  h.solution.current.integrable_field h.solution.measurable h.solution.nonneg
    h.field.measurable h.expansion

theorem gradients (hs : s ∈ Icc 0 t) : GradientSlab q w e s :=
  ⟨Inviscid.probability_prefix h.probability hs.2, (h.finite s hs).fisher,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) h.solution.gradient⟩

theorem ceiling : ContinuousOn (entropyCeiling q w f κ τ) (Icc 0 t) :=
  h.testing.continuousOn_ceiling h.positive.le h.basis h.split h.field
    (h.finite t (right_mem_Icc.mpr h.positive.le)).fisher τ

theorem continuous (hr : TraceReference r t c) :
    ContinuousOn (curve q (entropyCeiling q w f κ τ) r) (Icc 0 t) := by
  obtain ⟨_, hl⟩ := h.limit
  exact curve_continuous h.positive hl h.ceiling hr

theorem endpoint (hr : TraceReference r t c) (a) (ha : a ∈ Icc 0 t) :
    EntropyEndpoint (Measure.pi fun _ => torusVolume d) (q a) (productDensity N (r a)) :=
  ⟨ae_of_all _ (h.solution.nonneg a), ae_of_all _ fun x => (hr.prod_pos ha x).le,
    ae_of_all _ fun x hx => ((hr.prod_pos ha x).ne' hx).elim, (h.finite a ha).entropy,
    (hr.log_product_bounded ha).weighted (integrable_of_integral_eq_one (h.solution.mass a ha))⟩

end Path

end RoughReference

end JabinWang
