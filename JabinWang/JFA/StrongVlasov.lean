import JabinWang.JFA.DistributionalData
import JabinWang.JFA.WeakComparison

/-!
# The strong Vlasov reference on Euclidean phase space

The spatial hypothesis uses the W¹,∞ part of the regularity in the
paper. The equation holds in distributions, with no pointwise bound on
a time derivative or velocity Laplacian.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V} {μ : Measure (Phase V)}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T B δ θ M : ℝ}

def velocityGradient (q : ℝ → Phase V → ℝ) (S : ℝ → Phase V → V) (u : Point V) :=
  q u.1 u.2 • S u.1 u.2

/-- The strong reference. X is the weak position derivative and S
represents the velocity score. All derivative bounds are essential
bounds on the time cylinder. -/
structure StrongVlasov (μ : Measure (Phase V)) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V) (q : ℝ → Phase V → ℝ)
    (X : Point V → V) (S : ℝ → Phase V → V) (σ T : ℝ) : Prop where
  positive : 0 < T
  path : DensityPath μ q T
  space : Measurable X
  score : Measurable (Function.uncurry S)
  bounded : ∃ B ≥ 0, ∀ᵐ u ∂cylinder μ T,
    q u.1 u.2 ≤ B ∧ ‖X u‖ ≤ B ∧ ‖velocityGradient q S u‖ ≤ B
  dx : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ v,
    WeakPartial μ (q s) (fun z => ⟪X (s,z),v⟫) (v,0)
  dv : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ v,
    WeakPartial μ (q s) (fun z => q s z * ⟪S s z,v⟫) (0,v)
  equation : KineticEquation (cylinder μ T) e (Function.uncurry q)
    (transportTerm (meanDrift μ Prod.fst K q) X (velocityGradient q S))
    (velocityGradient q S) σ T

/-- Uniform integrability condition (1.8) in the form used by the proof. -/
def ScoreBound (μ : Measure (Phase V)) (q : ℝ → Phase V → ℝ) (S : ℝ → Phase V → V)
    (δ θ T : ℝ) : Prop :=
  0 < δ ∧ 1 ≤ θ ∧ ∀ᵐ s ∂volume.restrict (Icc 0 T),
    ExponentialBound (laws μ q s) (fun z => ‖S s z‖) δ θ

/-- A representative continuous up to both endpoint traces. -/
def ContinuousTrace (q : ℝ → Phase V → ℝ) (T : ℝ) :=
  ContinuousOn (Function.uncurry q) (Icc 0 T ×ˢ (univ : Set (Phase V)))

variable [μ.IsAddHaarMeasure]

omit [BorelSpace V] in
theorem ContinuousTrace.bound (h : ContinuousTrace q T) (hT : 0 < T)
    (hb : ∀ᵐ w ∂cylinder μ T, q w.1 w.2 ≤ B) :
    ∀ s ∈ Icc 0 T, ∀ z, q s z ≤ B := by
  unfold ContinuousTrace at h
  have he : Function.uncurry q =ᵐ[(ambient μ).restrict (Icc 0 T ×ˢ univ)]
      fun w => min (q w.1 w.2) B := by
    rw [cylinder_eq] at hb
    exact hb.mono fun _ hw => (min_eq_left hw).symm
  have hs : Icc 0 T ×ˢ (univ : Set (Phase V)) ⊆ closure (interior (Icc 0 T ×ˢ univ)) := by
    rw [interior_prod_eq,interior_univ,closure_prod_eq,closure_univ,closure_interior_Icc hT.ne]
  have hh := Measure.eqOn_of_ae_eq he h (h.inf continuousOn_const) hs
  intro s hs z
  exact min_eq_left_iff.mp (hh (show (s,z) ∈ _ from ⟨hs,mem_univ _⟩)).symm

namespace StrongVlasov

variable (hK : BoundedForce K M) (h : StrongVlasov μ K e q X S σ T)
include h

omit [μ.IsAddHaarMeasure] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem joint : ∀ᵐ s ∂volume.restrict (Icc 0 T), JointVelocity μ (q s) (S s) := by
  exact h.dv.mono fun s hs => ⟨h.score.comp (measurable_const.prodMk measurable_id),hs⟩

include hK

theorem distributional (hc : ContinuousTrace q T) :
    ∃ B, DistributionalData μ e (meanDrift μ Prod.fst K q)
      (Function.uncurry q) X (velocityGradient q S) σ T B := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  have hu := hc.bound h.positive (hb.mono fun _ hw => hw.1)
  refine ⟨max B M,h.positive,hB.trans (le_max_left _ _),h.path.measurable,h.space,
    h.path.measurable.smul h.score,hK.mean_measurable h.path.measurable,h.path.nonneg,?_,
    hb.mono fun _ hw => hw.2.1.trans (le_max_left _ _),
    hb.mono fun _ hw => hw.2.2.trans (le_max_left _ _),?_,h.dx,?_,h.equation⟩
  · intro w hw
    change ‖q w.1 w.2‖ ≤ _
    rw [Real.norm_of_nonneg ((h.path.density _ hw).nonneg _)]
    exact (hu _ hw _).trans (le_max_left _ _)
  · intro s hs z
    have hA := (hK.meanDrift_bound (q := q) measurable_fst (h.path.density s hs)).1
    exact (hA z).trans (le_max_right _ _)
  · filter_upwards [h.dv] with s hs
    intro v
    simpa only [velocityGradient,real_inner_smul_left,Function.uncurry_apply_pair] using hs v

theorem approximation (hc : ContinuousTrace q T) :
    ∃ C Q D, Approximation μ e (meanDrift μ Prod.fst K q) q S σ T C Q D := by
  obtain ⟨_,hd⟩ := h.distributional hK hc
  exact hd.approximation hc (fun _ _ _ => rfl) (ae_of_all _ fun _ => rfl)

variable {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]

omit h in
/-- All the regularization and orthogonality assertions needed for
comparison follow from the Sobolev solution and (1.8). -/
theorem regular (hs : StrongVlasov (dx.prod dv) K e q X S σ T)
    (hc : ContinuousTrace q T) (hexp : ScoreBound (dx.prod dv) q S δ θ T) :
    RegularReference (dx.prod dv) K q S σ T δ θ := by
  obtain ⟨B,_,hb⟩ := hs.bounded
  refine ⟨reference_of_joint hs.path.density hexp.1 hexp.2.1 ?_,hs.path.measurable,
    ⟨B,hc.bound hs.positive (hb.mono fun _ hw => hw.1)⟩,d,e,hs.approximation hK hc⟩
  exact hs.joint.and hexp.2.2

end StrongVlasov
end
end JabinWang.JFA
