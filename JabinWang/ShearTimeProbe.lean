import JabinWang.ShearDiffusionTest
import JabinWang.ShearDualCutoff

/-!
# Testing the selected continuous reference at short times
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

open FlowEnergy Inviscid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {u : ℝ × Cell d → ℝ}
  {P : Fin d → Cell d → ℝ} {F : Cell d → E}

variable {s : ℝ}

theorem flux_lower (hu : SelectedDensity r u T c B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hf : Profile i f) (hpq : p.HolderConjugate q)
    (hc : ∀ᵐ x ∂torusVolume d, |u (s,x) - datum i a x| ≤ a/4)
    (hσ : DiffusionTest (fun x => u (s,x)) i σ q M)
    (hz : PeriodicTest z) (ht : Transverse i z) :
    k * (a/4) * pairing f z - (cost κ B C + M) * moment q z ≤
      SingularFlow.flux κ (shear i e f) (Function.curry u) e σ (fun y => sine i y * z y) s := by
  let v := fun x => u (s,x)
  have hv := Slice.of_regular (hu.regular hC) s
  have heq : torusVelocity κ (shear i e f) (Function.curry u) e s =
      SingularFlow.velocity κ (shear i e f) e v := funext fun j => funext fun x =>
    SingularFlow.velocity_eq he _ _ _ _ j x
  have htest := (sine_test i).product hz
  unfold SingularFlow.flux
  rw [heq, cellFluxAction, Finset.sum_add_distrib, show Function.curry u s = v from rfl,
    split_transport hv hC he hk hf htest]
  refine le_trans ?_ (add_le_add
    (add_le_add (hf.transport_lower hv.continuous.measurable hv.upper hc hz ht)
      (mean_lower hv hC he hk hd hpq hz i)) (hσ _ hz ht))
  exact le_of_eq (by ring)

theorem observation_bound (hu : SelectedDensity r u T c B C) (hC : 0 ≤ C)
    (h0 : r 0 =ᵐ[torusVolume d] datum i a) (ha : 0 < a)
    (hc : ∀ᵐ x ∂torusVolume d, |u (s,x) - datum i a x| ≤ a/4)
    (hpq : p.HolderConjugate q) (hz : PeriodicTest z) :
    let y := cellObservation (Function.curry u) (fun x => sine i x * z x)
    y s - y 0 ≤ a/4 * moment q z := by
  have hs := Slice.of_regular (hu.regular hC)
  have hψ := (sine_test i).product hz
  let v := fun x => u (s,x) - u (0,x)
  have hv : ∀ᵐ x ∂torusVolume d, |v x| ≤ a/4 := by
    filter_upwards [hc, ae_restrict_of_ae hu.initial, h0] with x hx he hx0
    simpa only [v,show u (0,x) = datum i a x from he.trans hx0] using hx
  have hm : Continuous v := (hs s).continuous.sub (hs 0).continuous
  have h := holder_bounded hpq hm.aestronglyMeasurable (by positivity) hv hz i
  dsimp only [cellObservation,Function.curry_apply]
  rw [← integral_sub (hψ.integrable_mul_right (hs s).integrable)
    (hψ.integrable_mul_right (hs 0).integrable)]
  simp only [← sub_mul]
  exact (le_abs_self _).trans h

/-- The same observation time works for every conjugate pair. -/
theorem probe (hu : SelectedDensity r u T c B C) (hC : 0 ≤ C)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hf : Profile i f) (h : CompactFluxEquation κ (shear i e f) (Function.curry u) e σ T)
    (h0 : r 0 =ᵐ[torusVolume d] datum i a) (ha : 0 < a)
    (ht : t ∈ Ioc 0 T)
    (hc : ∀ s ∈ Icc 0 t, ∀ᵐ x ∂torusVolume d, |u (s,x) - datum i a x| ≤ a/4)
    (hpq : p.HolderConjugate q)
    (hσ : ∀ᵐ s ∂volume.restrict (Icc 0 T), DiffusionTest (r s) i σ q M)
    (hz : PeriodicTest z) (hz' : Transverse i z) :
    t * (k * (a/4) * pairing f z - (cost κ B C + M) * moment q z) ≤ a/4 * moment q z := by
  have hT := ht.1.le.trans ht.2
  have hr := SingularFlow.selected_reference hu hC
  have hψ := (sine_test i).product hz
  refine short_rate (SingularFlow.selected_interior hu hC hT h _ hψ)
    (hr.pairing hT hψ) (SingularFlow.flux_integrable hr hT he (hf.divergence he) hk hψ σ)
    ht (fun s hs => observation_bound hu hC h0 ha (hc s hs) hpq hz) ?_
  have hi := Icc_subset_Icc_right (a := (0 : ℝ)) ht.2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hi hσ,
    ae_restrict_of_ae_restrict_of_subset hi hu.agree, ae_restrict_mem measurableSet_Icc]
    with s hσs hs hst
  exact flux_lower hu hC he hk hd hf hpq (hc s hst) (hσs.congr (ae_restrict_of_ae hs)) hz hz'

end ShearRegularity

end JabinWang
