import JabinWang.JFA.Kinetic

/-!
# Theorem 3 from a joint distributional velocity derivative

All derivatives are specified using compact tests on the full phase space.
The law may have vacuum and the force is bounded in the essential norm.
-/

namespace JabinWang.JFA

open MeasureTheory
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure] [NoAtoms dx]
    {q : V × V → ℝ} {S : V × V → V} {k : V → V} {N : ℕ}

/-- The exponential estimate for the product density in Euclidean phase space. -/
theorem theorem3_joint_ae (hn : 0 < N) (hq : Density (dx.prod dv) q)
    (hw : JointVelocity (dx.prod dv) q S) (hk : MemLp k ∞ dx) (h0 : k 0 = 0)
    (hfin : lpRate (lawOfDensity (dx.prod dv) q) (fun z => ‖S z‖) < ⊤)
    (hsmall : (eLpNorm k ∞ dx).toReal *
      (lpRate (lawOfDensity (dx.prod dv) q) (fun z => ‖S z‖)).toReal <
      1 / (8 * Real.exp 1 ^ 2)) :
    let μ := lawOfDensity (dx.prod dv) q
    let r := ratio (eLpNorm k ∞ dx).toReal (lpRate μ (fun z => ‖S z‖)).toReal
    let W := fun z : Fin N → V × V => productDensity N q z *
      Real.exp |remainder μ Prod.fst (fun x y => k (x-y)) S z|
    Integrable W (iid (dx.prod dv) N) ∧
      (∫ z, W z ∂iid (dx.prod dv) N) ≤ 5 + 6 * (r / (1 - r ^ 2)) ^ 2 := by
  haveI := hq.probability
  have hπ : Measure.QuasiMeasurePreserving Prod.fst (lawOfDensity (dx.prod dv) q) dx :=
    Measure.quasiMeasurePreserving_fst.mono_left (withDensity_absolutelyContinuous _ _)
  have hl := lpGrowth_of_rate hw.measurable.norm.aestronglyMeasurable hfin
  obtain ⟨hi,he⟩ := theorem3_ae hπ hn (hw.score_of_growth hq hl) hk h0 hfin hsmall
  rw [← hq.tensor_law N, (hq.tensor N).weighted] at hi
  rw [← hq.tensor_law N, (hq.tensor N).integral] at he
  exact ⟨hi,he⟩

end JabinWang.JFA
