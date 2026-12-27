import JabinWang.ComparisonInteraction
import JabinWang.ComparisonSpatial

/-!
# The fixed-time transposition identity under particle laws
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open FirstOrder

variable {μ : Measure (State N d)}

theorem transposed_slice (W U) (q : ℝ → (Fin N → Cell d) → ℝ) (p : ℝ × Cell d → ℝ)
    (g : ℝ → Fin d → Cell d → ℝ) (u : Fin N → State N d → E) (e : Fin d → E) (s : ℝ)
    (H : ℝ → Fin (d*d) → Cell d → ℝ) :
    let D := kernelFields W U g H s
    let r := Function.curry p s
    let μ := particleSlice q s
    transposed W U p g u e μ =
      -(((∑ i, ∑ k, ∫ z, component u e i (col k) z *
        fluct r (reversed D r k) i z ∂μ) -
       ∑ i : Fin N, ∑ k, ∫ z, columnMean D r k (z.2 i) ∂μ) / N) +
       (∑ i, ∑ j, ∫ z, difference D r u e i j z * fluct r (D.U j) i z ∂μ) / N := by
  intro D r μ
  unfold transposed
  refine congrArg₂ (· + ·) (congrArg Neg.neg (congrArg (· / (N : ℝ))
    (congrArg₂ (· - ·) ?_ ?_))) (congrArg (· / (N : ℝ)) ?_)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [particleSlice_time q s] with z hz
    simp only [matrixTerm, matrixRow, hz]
    rfl
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [particleSlice_time q s] with z hz
    simp only [column, hz]
    rfl
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [particleSlice_time q s] with z hz
    simp only [vectorTerm, vectorRow, hz]
    rfl

/-- Combine the row and column corrections *before* passing to the
weak limit, so no Hessian is paired with a rough particle density. -/
theorem Profile.transpose (h : Profile r c G)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hsol : UncenteredEntropySolution q w e F f W U τ t) :
    ∀ᵐ a ∂volume.restrict (Icc 0 t),
      reducedInteraction (torusVolume d) q r (densityScore q w) e (fields W U r) a =
        transposed W U (Function.uncurry r) (testGradient (Function.uncurry r))
          (densityScore q w) e (particleSlice q a) := by
  have hg : testGradient (Function.uncurry r) = fun a => (classicalFields r a).grad := by
    funext a j
    exact h.test.partial a j
  rw [hg]
  filter_upwards [h.spatial_data he hk hsol, ae_restrict_mem measurableSet_Icc]
    with a ha hat
  obtain ⟨hs, hm, hsc⟩ := ha
  have hp := hsol.nonneg a
  haveI := particleSlice_probability hp (hsol.mass a hat)
  have hq := hsol.measurable.of_uncurry_left (x := a)
  have hb := h.bounds hk a
  rw [transposed_slice W U q _ _ _ e a (fun x => (classicalFields r x).hess)]
  refine (hs.interaction_identity hm hq hp hsc he).trans ?_
  rw [hs.reversed_matrix hm hq hp hsc he]
  exact congrArg (_ + ·) (hs.score_expansion hq hp hb.vector_meas hb.vector_bound
    (fun i j x => residual_inner _ _ _ he _ i j x) (hs.difference_integrable hsc))

end RoughReference

end JabinWang
