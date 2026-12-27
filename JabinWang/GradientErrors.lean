import JabinWang.EuclideanSobolev

/-!
# Independence of the marginal gradient representative
-/

namespace JabinWang
open MeasureTheory

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {T : ℝ}
  {w u : Fin N → ℝ × (Fin N → Cell d) → E}

/-- The three marginal norms depend only on the density. This also
applies when two different drift fields give the same particle law. -/
theorem GradientSlab.gradient_errors_eq (e : OrthonormalBasis (Fin d) ℝ E)
    (h : GradientSlab ρ w e T) (h' : GradientSlab ρ u e T) (k : ℕ) (r : ℝ → Cell d → ℝ) :
    marginalDerivativeError k w e r T = marginalDerivativeError k u e r T ∧
    euclideanSobolevError k ρ w e r T = euclideanSobolevError k ρ u e r T ∧
    marginalSobolevError k ρ w e r T = marginalSobolevError k ρ u e r T := by
  haveI := FiniteDimensional.of_fintype_basis e.toBasis
  haveI := FiniteDimensional.complete ℝ E
  let m := torusVolume d
  let ν := configurationMeasure m k T
  have he (b : Fin k ↪ Fin N) (i : Fin k) :
      marginalGradient m b w i =ᵐ[ν] marginalGradient m b u i :=
    (h.project b).unique e (h'.project b) i
  have hi (b : Fin k ↪ Fin N) (i : Fin k) :=
    eLpNorm_congr_ae (p := 1) ((he b i).sub (ae_eq_refl (tensorGradient k e r i)))
  refine ⟨iSup_congr fun b => iSup_congr (hi b), iSup_congr fun b => ?_,
    iSup_congr fun b => congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => hi b i)⟩
  have hj : jointVector (marginalGradient m b w) =ᵐ[ν] jointVector (marginalGradient m b u) := by
    filter_upwards [ae_all_iff.mpr (he b)] with z hz
    exact congrArg (WithLp.toLp 2) (funext hz)
  exact congrArg (_ + ·) (eLpNorm_congr_ae (hj.sub (ae_eq_refl (jointVector (tensorGradient k e r)))))

end JabinWang
