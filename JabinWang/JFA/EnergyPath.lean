import JabinWang.JFA.PolynomialEnvelope
import JabinWang.JFA.EnergyLimit

/-!
# Local Vlasov solutions with the full gradient estimates

Every time, including both endpoints, has the exponential bound.
The same path carries all deterministic polynomial bounds available
for the initial datum.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}

structure EnergyPath (μ : Measure (Phase V)) (W : Phase V → Phase V)
    (p : Phase V → ℝ) (q : ℝ → Phase V → ℝ) (τ T L A δ θ : ℝ) : Prop where
  positive : 0 < T
  initial : q 0 = p
  joint : Continuous (Function.uncurry q)
  regular : ∀ t, Regular μ W L A (q t)
  energy : ∀ t ∈ Icc 0 T, EnergyBound μ (q t) δ θ
  growth : τ = 0 → ∀ k ≥ 0, ∀ C ≥ 0, RelativeBound μ p (phaseMoment k) C →
    ∃ F ≥ 0, ∀ t ∈ Icc 0 T,
      RelativeBound μ (q t) (phaseMoment k) (F * Real.exp (F*T))

theorem EnergyPath.path (h : EnergyPath μ W p q τ T L A δ θ) : DensityPath μ q T :=
  ⟨h.joint.measurable,fun t _ => (h.regular t).toDensity⟩

variable {D : Translations dx} {dx₀ : Measure V} {B : ℝ} {l : V → V} {O : Set (Phase V)}
    [SigmaFinite dx] [IsLocallyFiniteMeasure dx] [dx₀.IsAddHaarMeasure] [dv.IsAddHaarMeasure]

theorem Window.solve (u : Window M δ θ B T)
    (ho : dx.prod dv = (dx₀.prod dv).restrict O) (hm : MeasurableSet O)
    (hK : BoundedForce (convolutionForce l) M) (hl : CompatibleKernel D l)
    (hp : Profile D dv L A p) (he : EnergyBound (dx.prod dv) p δ θ)
    (P : PositionPower D) (hτ : 0 ≤ τ) {b : Boundary (Phase V)}
    (hi : b.Interior (dx.prod dv)) (hw : Determines (dx.prod dv) D.reducePhase)
    (hs : Streaming (single V) b (vlasov D dv e τ hK).rule) :
    ∃ q, EnergyPath (dx.prod dv) D.reducePhase p q τ T (L * (2 * Real.exp B)) A (δ/2) θ ∧
      KineticPDE (single V) (dx.prod dv) e q
        (singleScore (meanDrift (dx.prod dv) Prod.fst (convolutionForce l) q)) τ T b := by
  have ha : dx.prod dv ≪ dx₀.prod dv := by
    rw [ho]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  obtain ⟨q,hq,hb⟩ := u.compact ha hK hl hp he P hτ hi hw hs
  refine ⟨q,⟨u.time,hq.initial,hq.joint,hq.regular,?_,?_⟩,hb⟩
  · intro t ht
    have hh (n) := u.grid ha hK hl hp he e τ n ht
    have hv (n) := (hh n).1.toRegular
    exact ((hq.localLimit _ ht).local_weak hv (hq.regular t) ho hm).energy_limit hv
      (hq.regular t) (fun n => (hh n).2.2)
  · rintro rfl k hk C hc hr
    exact u.polynomial ho hm hK hl hp he P hq hk hc hr


end
end JabinWang.JFA.Split
