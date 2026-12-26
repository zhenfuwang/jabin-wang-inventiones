import JabinWang.CanonicalDerivatives
import JabinWang.FluxIntegrability
import JabinWang.FluxMass
import JabinWang.HessianSize
import JabinWang.TorusSobolev

/-!
# From torus data to a measurable reference solution

A single Sobolev exponent suffices for the choice of representatives.
The Hessian size needed for the quantitative estimate is a separate
quantity determined by the density.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff ENNReal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : KernelDistribution d} {F : Cell d → E} {f : Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {e : Fin d → E} {σ t c : ℝ}

/-- Spatial assumptions on periodic lifts. All bounds and the initial
normalization are on the cell. The witnesses for the weak derivatives
may depend on the time slice without a measurable choice. -/
structure TorusReferenceData (r : ℝ → Cell d → ℝ) (t c : ℝ) : Prop where
  measurable : Measurable (Function.uncurry r)
  periodic : ∀ b : Fin d → ℤ, Function.Periodic (r 0) (fun j => (b j : ℝ))
  initial : (∫ x, r 0 x ∂torusVolume d) = 1
  lower : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ᵐ x ∂torusVolume d, c ≤ r s x
  spatial : ∃ M, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Icc 0 t), TorusSobolev (r s) M

/-- The ratio of the essential Hessian norm to its exponent, maximized
over all components and exponents. The potentials play no role. -/
noncomputable def densityHessianSize (r : ℝ → Cell d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  hessianSize (kernelFields 0 0 (canonicalGrad r) (canonicalHess r)) t

/-- Build a slab with the same density and jointly measurable derivatives.
The flux equation is used only for conservation of mass in this step. -/
theorem TorusReferenceData.slab (hr : TorusReferenceData r t c) (ht : 0 ≤ t)
    (heq : TorusFluxEquation κ F r e σ t)
    (W : Fin d → Fin d → Cell d → ℝ) (U : Fin d → Cell d → ℝ) :
    ∃ M, 0 ≤ M ∧ SobolevSlab r (kernelFields W U (canonicalGrad r) (canonicalHess r)) t c M := by
  obtain ⟨M, hM, hs⟩ := hr.spatial
  refine ⟨M, hM, hr.measurable, ?_, ?_, ?_⟩
  · filter_upwards [hs] with s h
    obtain ⟨D, hD⟩ := torusSobolev_iff.mp h
    exact hD.canonical W U
  · filter_upwards [hr.lower, hs] with s hl h
    exact periodic_ae_of_cell (p := fun y => c ≤ y) h.1.periodic hl
  · exact (heq.mass ht hr.measurable (hs.mono fun _ h => h.1)).mono fun _ h =>
      h.trans hr.initial

/-- Both time integrals in equation (2) are genuine Lebesgue integrals. -/
theorem TorusReferenceData.test_integrable (hr : TorusReferenceData r t c) (ht : 0 ≤ t)
    (heq : TorusFluxEquation κ F r e σ t)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e)
    {ψ : Cell d → ℝ} (hψ : PeriodicTest ψ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) :
    IntervalIntegrable (fun s => ((∫ x, r s x * ψ x ∂torusVolume d) -
      (∫ x, r 0 x * ψ x ∂torusVolume d)) * deriv η s) volume 0 t ∧
    IntervalIntegrable (fun s => cellFluxAction (r s) (torusVelocity κ F r e s) σ ψ * η s)
      volume 0 t := by
  obtain ⟨M, _, hs⟩ := hr.slab ht heq (kernelMatrix hκ hκ') (kernelVector hκ hκ')
  have hi := hψ.density_pairing ht hr.measurable (hs.spatial.mono fun _ h => h.density)
  exact ⟨(hi.sub intervalIntegrable_const).mul_continuousOn
      (hη.continuous_deriv (by simp)).continuousOn,
    (kernelSplit_chosen hκ hκ').cellFluxAction_mul_intervalIntegrable ht hs he hF
      (canonicalGrad_measurable hr.measurable) (canonicalHess_measurable hr.measurable)
      σ hψ hη.continuous⟩

end JabinWang
