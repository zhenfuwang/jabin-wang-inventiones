import JabinWang.JFA.FluxEquation
import JabinWang.JFA.StrongVlasov
import JabinWang.JFA.WeakContinuity

/-!
# Weak Vlasov and Liouville solutions specified by second-order tests

In either equation, the PDE is tested directly with compact smooth
functions. The other inputs are the weak derivative in the dissipation
term, the entropy inequality and a probability density at the traces.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {ι Y V : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  {μ : Measure (Phase V)} [SigmaFinite μ]
  {K : V → V → V} {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {M T τ : ℝ}

/-- The first two properties specify the unknowns in the PDE and entropy
inequality. The equation differentiates the test twice in velocity. -/
structure WeakData (X : Coordinates ι Y V) (m : Measure Y)
    (e : OrthonormalBasis (Fin d) ℝ V)
    (p : ℝ → Y → ℝ) (b U : ℝ → Y → ι → V) (τ T : ℝ) (B : Boundary Y := .free Y) : Prop where
  path : DensityPath m p T
  score : FluxScore X m p U τ T
  equation : KineticPDE X m e p b τ T B
  entropy : Dissipates m p U τ T

abbrev VlasovData (μ : Measure (Phase V)) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V)
    (p : ℝ → Phase V → ℝ) (U : ℝ → Phase V → V) (τ T : ℝ) :=
  WeakData (single V) μ e p (singleScore (meanDrift μ Prod.fst K p)) (singleScore U) τ T

abbrev LiouvilleData (μ : Measure (Phase V)) (K : V → V → V)
    (e : OrthonormalBasis (Fin d) ℝ V) {N : ℕ} (p : ℝ → (Fin N → Phase V) → ℝ)
    (U : ℝ → (Fin N → Phase V) → Fin N → V) (τ T : ℝ) :=
  WeakData (particles N V) (iid μ N) e p (particleDrift Prod.fst K N) U τ T

theorem KineticPDE.vlasov {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
    (he : KineticPDE (single V) μ e p (singleScore (meanDrift μ Prod.fst K p)) τ T)
    (hp : DensityPath μ p T) (hu : FluxScore (single V) μ p (singleScore U) τ T)
    (hK : BoundedForce K M) (hT : 0 ≤ T) (hτ : 0 ≤ τ)
    (hf : PathIntegrable (laws μ p) (fisher τ (singleScore U)) T) :
    WeakVlasov μ K p U τ T :=
  he.law (frame_single V) hp hu hT hK.nonneg hτ (fun _ => hK.mean_measurable hp.measurable)
    (fun s hs z _ => (hK.meanDrift_bound (q := p) measurable_fst (hp.density s hs)).1 z) hf

theorem VlasovData.weak {p : ℝ → Phase V → ℝ} {U : ℝ → Phase V → V}
    (h : VlasovData μ K e p U τ T) (hK : BoundedForce K M) (hT : 0 ≤ T) :
    WeakVlasov μ K p U τ T :=
  h.equation.vlasov h.path h.score hK hT h.entropy.nonneg h.entropy.fisher

theorem LiouvilleData.weak {N : ℕ} {p : ℝ → (Fin N → Phase V) → ℝ}
    {U : ℝ → (Fin N → Phase V) → Fin N → V} (h : LiouvilleData μ K e p U τ T)
    (hK : BoundedForce K M) (hT : 0 ≤ T) (hn : 0 < N) :
    WeakLiouville μ K p U τ T :=
  h.equation.law (frame_particles N V) h.path h.score hT hK.nonneg h.entropy.nonneg
    (fun i => (hK.particleDrift_measurable measurable_fst 0 i).comp measurable_snd)
    (fun s _ z i => hK.particleDrift_le Prod.fst hn s z i) h.entropy.fisher

end
end JabinWang.JFA
