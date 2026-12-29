import JabinWang.JFA.Selection

/-!
# Expected empirical measures after Theorem 2

Every label has the same law under an exchangeable density. Testing
with an indicator identifies the mean of the empirical measure on
every measurable set, including for samples with repeated positions.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section


variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SigmaFinite m]
  {N : ℕ} {p : (Fin N → Z) → ℝ} {φ : Z → ℝ}

theorem label_integral (hp : Density (iid m N) p) (he : ExchangeableDensity m p)
    (i j : Fin N) (φ : Z → ℝ) :
    (∫ z, φ (z i) ∂lawOfDensity (iid m N) p) =
      ∫ z, φ (z j) ∂lawOfDensity (iid m N) p := by
  rw [hp.integral,hp.integral]
  let e := Equiv.swap i j
  have hm := (measurePreserving_piCongrLeft (fun _ : Fin N => m) e).symm
  refine (hm.integral_comp' (fun z => p z * φ (z i))).symm.trans ?_
  conv_rhs => arg 2; ext z; rw [← show e i = j from Equiv.swap_apply_left i j]
  exact integral_congr_ae ((he e).mul (ae_eq_refl _))

theorem empirical_mean_test (hp : Density (iid m N) p) (he : ExchangeableDensity m p)
    (i : Fin N) (hφ : BoundedObservable φ) :
    (∫ z, (∫ y, φ y ∂empiricalLaw z) ∂lawOfDensity (iid m N) p) =
      ∫ z, φ (z i) ∂lawOfDensity (iid m N) p := by
  haveI := hp.probability
  have hi (j : Fin N) : Integrable (fun z => φ (z j)) (lawOfDensity (iid m N) p) :=
    (hφ.comp (measurable_pi_apply j)).integrable _
  simp_rw [integral_empirical _ hφ.measurable]
  rw [integral_div,integral_finset_sum _ (fun j _ => hi j)]
  simp_rw [fun j => label_integral hp he j i φ]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)).ne']

theorem empirical_mean (hp : Density (iid m N) p) (he : ExchangeableDensity m p)
    (i : Fin N) {s : Set Z} (hs : MeasurableSet s) :
    (∫ z, (empiricalLaw z).real s ∂lawOfDensity (iid m N) p) =
      ((lawOfDensity (iid m N) p).map (Function.eval i)).real s := by
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : BoundedObservable g := by
    refine ⟨measurable_const.indicator hs,1,fun z => ?_⟩
    by_cases hz : z ∈ s <;> simp [g,hz]
  have h := empirical_mean_test hp he i hg
  have hm : Measurable (Function.eval i : (Fin N → Z) → Z) := measurable_pi_apply i
  rw [← integral_map hm.aemeasurable hg.measurable.aestronglyMeasurable] at h
  simpa only [g,integral_indicator_const _ hs,smul_eq_mul,mul_one] using h


end
end JabinWang.JFA
