import JabinWang.MarginalTransport
import JabinWang.TransportOptimum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Recovering a density from its law on the quotient

The half-open choice of cell gives a measurable inverse on a set of
full measure. Therefore zero transport cost identifies the original
densities almost everywhere, with no ambiguity at the seams.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {f g : (Fin N → Cell d) → ℝ} {p : ℝ}

noncomputable def fundamentalLift (y : Fin N → FlatTorus d) : Fin N → Cell d :=
  fun i j => (AddCircle.measurableEquivIco 1 0 (y i j) : ℝ)

theorem measurable_fundamentalLift : Measurable (fundamentalLift (N := N) (d := d)) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i)))

theorem fundamentalLift_torusProjection (N d : ℕ) :
    fundamentalLift ∘ torusProjection =ᵐ[Measure.pi fun _ : Fin N => torusVolume d] id := by
  have hc : ∀ᵐ x ∂torusVolume d, x ∈ Set.univ.pi (fun _ => Ico (0 : ℝ) 1) :=
    ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have ha (i : Fin N) := (measurePreserving_eval (fun _ : Fin N => torusVolume d)
    i).quasiMeasurePreserving.ae hc
  filter_upwards [ae_all_iff.mpr ha] with x hx
  funext i j
  have hj : x i j ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hx i j trivial
  exact congrArg Subtype.val ((AddCircle.measurableEquivIco 1 0).apply_symm_apply ⟨x i j, hj⟩)

theorem torusLaw_lift (f : (Fin N → Cell d) → ℝ) :
    (torusLaw f).map fundamentalLift = lawOfDensity (Measure.pi fun _ => torusVolume d) f := by
  rw [torusLaw, Measure.map_map measurable_fundamentalLift continuous_torusProjection.measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact (withDensity_absolutelyContinuous _ _).ae_le (fundamentalLift_torusProjection N d)

theorem torusLaw_eq_iff (hMf : Measurable f) (hMg : Measurable g)
    (hf : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ f x)
    (hg : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ g x) :
    torusLaw f = torusLaw g ↔ f =ᵐ[Measure.pi fun _ => torusVolume d] g := by
  refine ⟨fun h => ?_, torusLaw_congr⟩
  have he := congrArg (fun μ : Measure (Fin N → FlatTorus d) => μ.map fundamentalLift) h
  simp only [torusLaw_lift] at he
  have ha := (withDensity_eq_iff_of_sigmaFinite hMf.ennreal_ofReal.aemeasurable
    hMg.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [ha, hf, hg] with x hx hfx hgx
  exact (ENNReal.ofReal_eq_ofReal_iff hfx hgx).mp hx

theorem wasserstein_torusLaw_eq_zero_iff (hp : 0 < p) (hMf : Measurable f) (hMg : Measurable g)
    (hf : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ f x)
    (hg : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ g x)
    (hfm : (∫ x, f x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hgm : (∫ x, g x ∂Measure.pi fun _ => torusVolume d) = 1) :
    wasserstein p (torusLaw f) (torusLaw g) = 0 ↔ f =ᵐ[Measure.pi fun _ => torusVolume d] g := by
  haveI := torusLaw_probability hf hfm
  haveI := torusLaw_probability hg hgm
  exact (wasserstein_eq_zero_iff hp).trans (torusLaw_eq_iff hMf hMg hf hg)

end JabinWang
