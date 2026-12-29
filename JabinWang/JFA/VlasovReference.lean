import JabinWang.JFA.PhaseTranslation
import JabinWang.JFA.TransportCancellation

/-!
# Vlasov reference specified by the second-order equation

Both solutions now satisfy the same compact test equation. The strong
reference also has bounded W¹,¹ and W¹,∞ norms in phase and satisfies
the exponential condition (1.8). Time continuity of test pairings is
a consequence.
-/

namespace JabinWang.JFA
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {μ : Measure (Phase V)} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {K : V → V → V} {q : ℝ → Phase V → ℝ} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

structure VlasovReference (μ : Measure (Phase V)) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V) (q : ℝ → Phase V → ℝ)
    (X : Point V → V) (S : ℝ → Phase V → V) (σ T δ θ : ℝ) : Prop where
  positive : 0 < T
  diffusion : 0 ≤ σ
  path : DensityPath μ q T
  space : Measurable X
  score : Measurable (Function.uncurry S)
  mass : GradientMass μ q X S T
  bounded : ∃ B ≥ 0, ∀ᵐ u ∂cylinder μ T,
    q u.1 u.2 ≤ B ∧ ‖X u‖ ≤ B ∧ ‖velocityGradient q S u‖ ≤ B
  dx : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ v,
    WeakPartial μ (q s) (fun z => ⟪X (s,z),v⟫) (v,0)
  dv : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ v,
    WeakPartial μ (q s) (fun z => q s z * ⟪S s z,v⟫) (0,v)
  exponential : ScoreBound μ q S δ θ T
  equation : KineticPDE (single V) μ e q (singleScore (meanDrift μ Prod.fst K q)) σ T

variable [SigmaFinite μ]

theorem VlasovReference.weak (h : VlasovReference μ K e q X S σ T δ θ)
    (hK : BoundedForce K M) : WeakVlasov μ K q S σ T :=
  h.exponential.weak h.path h.score h.dv h.equation hK h.positive.le h.diffusion

theorem VlasovReference.continuity (h : VlasovReference μ K e q X S σ T δ θ)
    (hK : BoundedForce K M) : TestContinuity μ q T :=
  (h.weak hK).transport.testContinuity h.path h.positive.le

def transportDiv (q : ℝ → Phase V → ℝ) (X G : Point V → V)
    (a : ℝ → Phase V → V) (ψ : Point V → ℝ) (u : Point V) :=
  q u.1 u.2 * fderiv ℝ ψ u (0,u.2.2,a u.1 u.2) + transportTerm a X G u * ψ u

omit [dv.IsAddHaarMeasure] in
/-- Cancellation at almost every time, for any one compact test. -/
theorem VlasovReference.cancellation (h : VlasovReference (dx.prod dv) K e q X S σ T δ θ)
    (hK : BoundedForce K M) {ψ : Point V → ℝ}
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), Vanishes (dx.prod dv)
      (fun z => transportDiv q X (velocityGradient q S) (meanDrift (dx.prod dv) Prod.fst K q)
        ψ (s,z)) := by
  obtain ⟨_,_,hm⟩ := h.mass
  filter_upwards [ae_restrict_mem measurableSet_Icc,hm,h.dx,h.dv] with s ht hi hx hv
  have hq := h.path.density s ht
  haveI : IsProbabilityMeasure (laws (dx.prod dv) q s) := hq.probability
  have hg (v) : WeakPartial (dx.prod dv) (q s)
      (fun z => ⟪velocityGradient q S (s,z),v⟫) (0,v) := by
    simpa only [velocityGradient,real_inner_smul_left] using hv v
  have hd' : ContDiff ℝ ∞ (fun z => ψ (s,z)) := hd.comp (contDiff_const.prodMk contDiff_id)
  have ha := transport_div e hq.integrable.locallyIntegrable hi.1.locallyIntegrable
    hi.2.1.locallyIntegrable hx hg hd' (slice_compact hs s)
    (hK.field_measurable (μ := laws (dx.prod dv) q s) measurable_fst) (hK.field_le _)
  simp only [slice_derivative hd] at ha
  exact ha

end
end JabinWang.JFA
