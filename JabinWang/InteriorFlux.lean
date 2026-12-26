import JabinWang.FluxEquivalence
import JabinWang.InteriorTime
import JabinWang.TorusRegularity

/-!
# Compact time tests for the reference equation

The constant spatial test gives conservation of mass without an a priori
bound on the flux. With mass fixed, the slice estimates imply integrability
of the flux up to the terminal time. This yields equation (2) with arbitrary
moving tests on every closed subinterval starting at zero.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation (2) on product tests with temporal support strictly before t. -/
def InteriorFluxEquation (κ : KernelDistribution d) (F : Cell d → E)
    (r : ℝ → Cell d → ℝ) (e : Fin d → E) (σ t : ℝ) : Prop :=
  ∀ ψ, PeriodicTest ψ →
    InteriorBalance (fun s => ∫ x, r s x * ψ x ∂torusVolume d)
      (fun s => cellFluxAction (r s) (torusVelocity κ F r e s) σ ψ) t

variable {κ : KernelDistribution d} {F : Cell d → E} {f : Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {e : Fin d → E} {t u c σ : ℝ} {S : Set ℝ}

theorem TorusReference.restrict (hr : TorusReference r t c S) (hut : u ≤ t) :
    TorusReference r u c S := by
  have hi : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc_right hut
  refine ⟨hr.measurable, hr.periodic, hr.initial,
    ae_restrict_of_ae_restrict_of_subset hi hr.lower, ?_⟩
  intro p hp
  obtain ⟨M, hM, h⟩ := hr.spatial p hp
  exact ⟨M, hM, ae_restrict_of_ae_restrict_of_subset hi h⟩

theorem TorusFluxEquation.interior (h : TorusFluxEquation κ F r e σ t) :
    InteriorFluxEquation κ F r e σ t :=
  fun ψ hψ η hη => h ψ hψ η hη.smooth hη.terminal

namespace InteriorFluxEquation

theorem mass (h : InteriorFluxEquation κ F r e σ t) (hr : TorusReferenceData r t c) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), (∫ x, r s x ∂torusVolume d) = 1 := by
  have hψ : PeriodicTest (fun _ : Cell d => (1 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩
  have hc (j : Fin d) (a : ℝ) : cellPartial j (fun _ : Cell d => a) = fun _ => 0 := by
    funext x
    simp [cellPartial]
  have hw : InteriorBalance (fun s => ∫ x, r s x ∂torusVolume d) (fun _ => 0) t := by
    simpa [cellFluxAction, hc] using h _ hψ
  obtain ⟨M, _, hs⟩ := hr.spatial
  apply ae_Icc_of_interior
  intro u hu
  have hi : IntervalIntegrable (fun s => ∫ x, r s x ∂torusVolume d) volume 0 u := by
    simpa only [mul_one] using hψ.density_pairing hu.1.le hr.measurable
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hu.2.le)
        (hs.mono fun _ hq => hq.1))
  filter_upwards [hw.endpoints hu.1.le hu.2 hi intervalIntegrable_const] with s hs
  simpa [hr.initial, sub_eq_zero] using hs

/-- The end time u may equal t. The constant test and the Sobolev
assumptions give the two required time integrability statements. -/
theorem extend (h : InteriorFluxEquation κ F r e σ t) (hu : 0 ≤ u) (hut : u ≤ t)
    (hr : TorusReferenceData r t c)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) :
    TorusFluxEquation κ F r e σ u := by
  obtain ⟨M, _, hs⟩ := hr.spatial
  have ht := hu.trans hut
  have hsl : SobolevSlab r (kernelFields (kernelMatrix hκ hκ') (kernelVector hκ hκ')
      (canonicalGrad r) (canonicalHess r)) t c M := by
    refine ⟨hr.measurable, ?_, ?_, h.mass hr⟩
    · filter_upwards [hs] with s hq
      obtain ⟨D, hD⟩ := torusSobolev_iff.mp hq
      exact hD.canonical _ _
    · filter_upwards [hr.lower, hs] with s hl hq
      exact periodic_ae_of_cell (p := fun y => c ≤ y) hq.1.periodic hl
  have hi : uIcc 0 u ⊆ uIcc 0 t := by
    rw [uIcc_of_le hu, uIcc_of_le ht]
    exact Icc_subset_Icc_right hut
  intro ψ hψ η hη hend
  have hp := hψ.density_pairing ht hr.measurable (hs.mono fun _ hq => hq.1)
  have hw := (kernelSplit_chosen hκ hκ').cellFluxAction_mul_intervalIntegrable
    ht hsl he hF (canonicalGrad_measurable hr.measurable) (canonicalHess_measurable hr.measurable)
    σ hψ (continuous_const (y := (1 : ℝ)))
  simp only [mul_one] at hw
  exact (h ψ hψ).extend hu hut (hp.mono_set hi) (hw.mono_set hi) hη hend

theorem spaceTime (h : InteriorFluxEquation κ F r e σ t) (hu : 0 < u) (hut : u ≤ t)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) :
    SpaceTimeFluxEquation κ F r e σ u :=
  (torusFlux_iff_spaceTime hu ((hr.restrict hut).data hp).1 hκ hκ' he hF).mp
    (h.extend hu.le hut (hr.data hp).1 hκ hκ' he hF)

end InteriorFluxEquation

theorem interiorFlux_iff_spaceTime (ht : 0 < t) (hr : TorusReferenceData r t c)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) :
    InteriorFluxEquation κ F r e σ t ↔ SpaceTimeFluxEquation κ F r e σ t :=
  ⟨fun h => (torusFlux_iff_spaceTime ht hr hκ hκ' he hF).mp
    (h.extend ht.le le_rfl hr hκ hκ' he hF), fun h => (h.toProducts ht.le hr).interior⟩

end JabinWang
