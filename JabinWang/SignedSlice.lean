import JabinWang.SignedTransfer
import JabinWang.ComparisonEvolution

/-!
# The two distributional actions coincide with the transposed formula
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder

variable {p : ℝ × Cell d → ℝ} {K : ℝ}

/-- Use the ordinary reference density and its weak gradient in each
convolution. No alternate lift of the diagonal is involved. -/
theorem signedInteraction_eq (hk : KernelSplit κ W U K)
    (hp : SelectedDensity r p T c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (s : ℝ) [IsProbabilityMeasure (particleSlice q s)]
    (h : ScoredLaw (particleSlice q s) u e) :
    signedInteraction (particleSlice q s) κ (Function.curry p s) (spatialGradient p s) =
      transposed W U p (spatialGradient p) u e (particleSlice q s) := by
  have ha := (hp.regular hC).slices s
  have hb : RelativeFlow.State (Function.curry p s) (spatialGradient p s) c (max B C) :=
    ⟨⟨ha.toTorusW11,ha.continuous,ha.lower,ha.measurable,
      fun j x => (ha.bound j x).trans (le_max_right _ _)⟩,hc,
      fun x => (hp.bounded (s,x)).trans (le_max_left _ _),hp.mass s⟩
  rw [h.transfer hk hb,transposed_slice W U q p (spatialGradient p) u e s 0]
  have hs (f : Fin (d*d) → ℝ) :
      (∑ k, f k) = ∑ a : Fin d, ∑ j : Fin d, f (finProdFinEquiv (a,j)) := by
    rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  unfold columnMean columnEntry reversed reverseEntry difference
  simp only [hs, row, col, score, RelativeFlow.score, kernelFields, translatedMatrix,
    Equiv.symm_apply_apply]

/-- The signed integrand with the prescribed empirical action and
the prescribed mean-field convolution, on the same time slice. -/
noncomputable def signedRate (q : ℝ → (Fin N → Cell d) → ℝ)
    (κ : KernelDistribution d) (p : ℝ × Cell d → ℝ) (s : ℝ) :=
  signedInteraction (particleSlice q s) κ (Function.curry p s) (spatialGradient p s)

theorem ParticleTestingData.signedRate_eq (h : ParticleTestingData q w e F T)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hp : SelectedDensity r p T c B C) (hc : 0 < c) (hC : 0 ≤ C) :
    signedRate q κ p =ᵐ[volume.restrict (Icc 0 T)] interactionRate q w e W U p := by
  have hu := scored_slices h.measurable h.nonneg h.mass
    (fisherGradient_of_joint h.measurable h.nonneg h.mass he h.fisher h.gradient) h.gradient
  filter_upwards [hu,ae_restrict_mem measurableSet_Icc] with s hs ht
  haveI := particleSlice_probability (h.nonneg s) (h.mass s ht)
  exact signedInteraction_eq hk hp hc hC s hs
end JabinWang
