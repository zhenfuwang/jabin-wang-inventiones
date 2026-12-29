import JabinWang.JFA.ReferenceEstimates
import JabinWang.JFA.Proposition1
import JabinWang.JFA.Euclidean

/-!
# Proposition 2 on Euclidean phase space

Local existence starts from a probability density and its distributional
weak gradients. The exponential scale is half the initial scale and the
bound is the initial integral. No entropy or moment hypothesis is added.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

open Split
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
    {ν : Measure (Phase V)} {X G : Phase V → V}

variable [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]

theorem Split.EnergyPath.reference (h : EnergyPath (dx.prod dv) W p q τ T L A δ θ)
    (hτ : 0 ≤ τ) (he : KineticPDE (single V) (dx.prod dv) e q
      (singleScore (meanDrift (dx.prod dv) Prod.fst K q)) τ T) :
    VlasovReference (dx.prod dv) K e q (positionGradient q) (velocityScore q) τ T δ θ := by
  obtain ⟨B,hB,hb⟩ := h.uniform
  exact ⟨h.positive,hτ,h.path,h.position_measurable,h.score_measurable,h.mass,
    ⟨B,hB,ae_of_all _ hb⟩,ae_of_all _ h.dx_weak,ae_of_all _ h.dv_weak,h.exponential,he⟩

variable [NoAtoms dx] {l : V → V} (e : OrthonormalBasis (Fin d) ℝ V)

/-- Proposition 2. The solution satisfies the precise hypotheses of
the comparison theorems as well as the full phase gradient estimates. -/
theorem proposition2_ae (hk : MemLp l ∞ dx) (hτ : 0 ≤ τ)
    (h : SobolevDatum (dx.prod dv) (dx.prod dv) p X G δ) :
    let θ := initialIntegral (dx.prod dv) p X G δ
    ∃ T > 0, ∃ q Y S, VlasovReference (dx.prod dv) (convolutionForce l) e q Y S τ T (δ/2) θ ∧
      ReferenceEstimates (dx.prod dv) (dx.prod dv) p X G q Y S τ T (δ/2) θ := by
  obtain ⟨k,he,_,hb⟩ := bounded_version hk
  obtain ⟨T,q,f,L,A,hq,hr,hw⟩ := h.construct (stable_flat dx p)
    Measure.restrict_univ.symm MeasurableSet.univ hb (compatible_flat dx k) (freePower dx)
    hτ (free_interior _) (determines_flat dx dv) (flat_vlasov dx dv e τ hb)
  exact ⟨T,hq.positive,q,_,_,(hq.reference hτ hw).change_force he,hr⟩


end
end JabinWang.JFA
