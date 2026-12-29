import JabinWang.JFA.KineticLabels
import JabinWang.JFA.ConcentratedRows

/-!
# Exchangeable kinetic solutions and independent sampling across sizes

The empirical assertion concerns the initial traces, so no pathwise
interpretation of an entropy solution is required. Even for smooth
forces the hypotheses on the initial data do not prescribe a coupling
across particle counts.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open Metric ProbabilityTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
    {d : ℕ} {dx : Measure V} [dx.IsAddHaarMeasure]
    [NoAtoms dx] {k : V → V} {σ : ℝ}

theorem kinetic_sampling (e : OrthonormalBasis (Fin d) ℝ V) (hk : MemLp k ∞ dx)
    (dv : Measure V) [dv.IsAddHaarMeasure] (hσ : 0 ≤ σ) :
    let m := dx.prod dv
    let f := model m
    ∃ u, InitialFamily m f u (fun _ => σ) σ 1 ∧
      ∃ T > 0, ∃ q Y S P U θ,
        VlasovReference m (convolutionForce k) e q Y S σ T (1/2) θ ∧
        ReferenceEstimates m m f (initialX f) (initialG f) q Y S σ T (1/2) θ ∧
        ParticleLimit m (convolutionForce k) e q u P U (fun _ => σ) 1 T ∧
        (∀ n, 0 < n → ∀ t, 0 ≤ t → ExchangeableDensity m (P n t)) ∧
        (∀ j : ℕ, 0 < j →
          Tendsto (fun n => uniformMarginal m j (P n) q T) atTop (𝓝 0)) ∧
        ∃ M : Measure (∀ n : ℕ, Fin n → Phase V), IsProbabilityMeasure M ∧
          iIndepFun (fun n : ℕ =>
            (Function.eval n : (∀ i : ℕ, Fin i → Phase V) → Fin n → Phase V)) M ∧
          (∀ n, 0 < n → MeasurePreserving (Function.eval n) M
            (lawOfDensity (iid m n) (P n 0))) ∧
          ∀ᵐ x ∂M, ¬ Tendsto (fun n => sampleLaw (model_density m).asProbability n (x n))
            atTop (𝓝 (model_density m).asProbability) := by
  let m := dx.prod dv
  let f := model m
  let μ := lawOfDensity m f
  haveI : IsProbabilityMeasure μ := (model_density m).probability
  let A : Set (Phase V) := closedBall 0 1
  let g := conditioned μ A
  obtain ⟨ha,hb⟩ := model_ball m
  have hg : Density μ g := conditioned_density isClosed_closedBall.measurableSet ha
  have hc := conditioned_bound μ A
  have hi := model_initial m (rare_rows hg hc) hσ
  obtain ⟨T,hT,q,Y,S,P,U,hq,hr,hp⟩ := local_chaos_ae e hk (model_datum m zero_lt_one)
    hi (fun hz => Or.inl (Eventually.of_forall fun _ => hz))
  obtain ⟨M,hM,hind,hrow,hfail⟩ := rare_coupling (model_density m).asProbability
    isClosed_closedBall hb hg (fun _ => conditioned_zero μ)
  have he (n) := reweight_symmetric f g n m
  refine ⟨_,hi,T,hT,q,Y,S,P,U,_,hq,hr,hp,
    fun n hn => (hp.solutions n hn).symmetry (he n),
    hp.fixed (Eventually.of_forall he),M,hM,hind,?_,hfail⟩
  intro n hn
  rw [(hp.solutions n hn).initial,reweight_law (model_density m) (rare_density hg n).measurable]
  exact hrow n

end
end JabinWang.JFA.Examples
