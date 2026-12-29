import JabinWang.JFA.BallConditioning

/-!
# Fixed labels in the kinetic initial data problem

The example works for every essentially bounded interaction and every
constant diffusivity. The initial bias on one label has bounded total
entropy cost. Failure of the specified marginal already occurs at the
initial time, independently of any choice of dynamics afterwards.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
open Metric

theorem model_initial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (m : Measure (Phase V)) [m.IsAddHaarMeasure] {σ : ℝ}
    {a : ∀ n : ℕ, (Fin n → Phase V) → ℝ}
    (h : RowFamily (lawOfDensity m (model m)) a) (hσ : 0 ≤ σ) :
    InitialFamily m (model m) (fun n => reweight (model m) (a n)) (fun _ => σ) σ 1 := by
  have hf := model_datum m zero_lt_one
  have hi := model_moment m
  exact h.initial hf.density (hf.density.entropy_of_moment le_rfl hf.bounded zero_lt_one hi)
    zero_lt_one hi hσ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [Nontrivial V]
    {d : ℕ} {dx : Measure V} [dx.IsAddHaarMeasure]
    [NoAtoms dx] {k : V → V} {σ : ℝ}

theorem kinetic_label (e : OrthonormalBasis (Fin d) ℝ V) (hk : MemLp k ∞ dx)
    (dv : Measure V) [dv.IsAddHaarMeasure] (hσ : 0 ≤ σ) :
    let m := dx.prod dv
    let f := model m
    ∃ u, InitialFamily m f u (fun _ => σ) σ 1 ∧
      ∃ T > 0, ∃ q Y S P U θ,
        VlasovReference m (convolutionForce k) e q Y S σ T (1/2) θ ∧
        ReferenceEstimates m m f (initialX f) (initialG f) q Y S σ T (1/2) θ ∧
        ParticleLimit m (convolutionForce k) e q u P U (fun _ => σ) 1 T ∧
        ∃ c : ℝ≥0∞, 0 < c ∧ ∀ n : ℕ,
          eLpNorm (marginalDensity m (first n) (P (n+1) 0) - productDensity 1 (q 0))
            1 (iid m 1) = c := by
  let m := dx.prod dv
  let f := model m
  let μ := lawOfDensity m f
  haveI : IsProbabilityMeasure μ := (model_density m).probability
  let A : Set (Phase V) := closedBall 0 1
  let g := conditioned μ A
  obtain ⟨ha,hb⟩ := model_ball m
  have hg : Density μ g := conditioned_density isClosed_closedBall.measurableSet ha
  have hc := conditioned_bound μ A
  have hi := model_initial m (tag_rows hg hc) hσ
  obtain ⟨T,hT,q,Y,S,P,U,hq,hr,hp⟩ := local_chaos_ae e hk (model_datum m zero_lt_one)
    hi (fun hz => Or.inl (Eventually.of_forall fun _ => hz))
  refine ⟨_,hi,T,hT,q,Y,S,P,U,_,hq,hr,hp,_,
    conditioned_error isClosed_closedBall.measurableSet hb,fun n => ?_⟩
  rw [(hp.solutions (n+1) (Nat.succ_pos n)).initial]
  exact (eLpNorm_congr_ae ((ae_eq_refl _).sub (tensor_congr 1 hr.initial))).trans
    (tag_error (model_density m) (model_pos m) hg n)

end
end JabinWang.JFA.Examples
