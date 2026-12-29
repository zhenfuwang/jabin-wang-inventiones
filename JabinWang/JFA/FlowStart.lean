import JabinWang.JFA.FlowTimes
import JabinWang.JFA.Proposition2

/-!
# Almost sure convergence from the initial Sobolev datum

Proposition 2 constructs the reference and the time interval. The
particle flow is supplied separately. The initial particles within
each row are independent, with no assumption between rows.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Split
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] [NoAtoms dx]
    {d : ℕ} {k : V → V} {f : Phase V → ℝ} {X G : Phase V → V} {δ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : ∀ n, Ω → Fin n → Phase V}

theorem deterministic_limit_ae (e : OrthonormalBasis (Fin d) ℝ V) (hk : MemLp k ∞ dx)
    (hf : SobolevDatum (dx.prod dv) (dx.prod dv) f X G δ)
    (hx : ∀ᶠ n in atTop, MeasurePreserving (x n) μ (iid (lawOfDensity (dx.prod dv) f) n)) :
    let θ := initialIntegral (dx.prod dv) f X G δ
    ∃ T > 0, ∃ q Y S, ∃ hq : VlasovReference (dx.prod dv) (convolutionForce k) e q Y S 0 T (δ/2) θ,
      ReferenceEstimates (dx.prod dv) (dx.prod dv) f X G q Y S 0 T (δ/2) θ ∧
      ∀ D : ∀ n, VolumeFlow (iid (dx.prod dv) n),
        (∀ᶠ n in atTop, (D n).solves (convolutionForce k) T) →
        ∀ᵐ ω ∂μ, VolumeFlow.convergesAtAllTimes D hq.path (fun n => x n ω) := by
  obtain ⟨T,hT,q,Y,S,hq,hr⟩ := proposition2_ae e hk (le_refl 0) hf
  refine ⟨T,hT,q,Y,S,hq,hr,fun D h => VolumeFlow.independent_all_times hk hq h ?_⟩
  have he : laws (dx.prod dv) q 0 = lawOfDensity (dx.prod dv) f :=
    withDensity_congr_ae (hr.initial.mono fun _ ha => congrArg ENNReal.ofReal ha)
  rwa [he]

end
end JabinWang.JFA
