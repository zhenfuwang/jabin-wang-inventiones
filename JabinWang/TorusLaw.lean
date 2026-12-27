import JabinWang.MarginalLaw
import JabinWang.TorusMeasure
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Laws on the flat torus

Push the densities from the half-open cell to the quotient by integer
translations. Use the maximum of the geodesic distances on the circles,
both within and across particles. This metric has diameter at most 1/2
independently of the dimension and number of observed particles.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

abbrev FlatTorus (d : ℕ) := Fin d → AddCircle (1 : ℝ)

variable {d k N : ℕ}

def torusPoint (x : Cell d) : FlatTorus d := fun j => (x j : AddCircle (1 : ℝ))

def torusProjection (x : Fin k → Cell d) : Fin k → FlatTorus d := fun i => torusPoint (x i)

theorem continuous_torusPoint : Continuous (torusPoint (d := d)) :=
  continuous_pi fun j => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply j)

theorem continuous_torusProjection : Continuous (torusProjection (d := d) (k := k)) :=
  continuous_pi fun i => continuous_torusPoint.comp (continuous_apply i)

theorem torus_edist_le (x y : Fin k → FlatTorus d) : edist x y ≤ 1 / 2 := by
  have h : dist x y ≤ 1 / 2 := by
    refine (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun i =>
      (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun j => ?_
    rw [dist_eq_norm]
    simpa using AddCircle.norm_le_half_period 1 (x := x i j - y i j) one_ne_zero
  rw [edist_dist]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])

noncomputable def torusLaw (f : (Fin k → Cell d) → ℝ) : Measure (Fin k → FlatTorus d) :=
  (lawOfDensity (Measure.pi fun _ => torusVolume d) f).map torusProjection

noncomputable def torusReferenceLaw (r : Cell d → ℝ) : Measure (FlatTorus d) :=
  (lawOfDensity (torusVolume d) r).map torusPoint

theorem torusLaw_probability {f : (Fin k → Cell d) → ℝ}
    (hf : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ f x)
    (hm : (∫ x, f x ∂Measure.pi fun _ => torusVolume d) = 1) :
    IsProbabilityMeasure (torusLaw f) := by
  haveI := lawOfDensity_probability hf hm
  exact Measure.isProbabilityMeasure_map continuous_torusProjection.measurable.aemeasurable

theorem torusLaw_product {r : Cell d → ℝ} (k : ℕ)
    (hr : ∀ x, 0 ≤ r x) (h : Measurable r) (hm : ∫ x, r x ∂torusVolume d = 1) :
    torusLaw (productDensity k r) = Measure.pi (fun _ : Fin k => torusReferenceLaw r) :=
  lawOfDensity_product_map k continuous_torusPoint.measurable hr h hm

theorem torusLaw_marginal {f : (Fin N → Cell d) → ℝ} (a : Fin k ↪ Fin N)
    (hf : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ f x)
    (hm : (∫ x, f x ∂Measure.pi fun _ => torusVolume d) = 1) :
    torusLaw (marginalDensity (torusVolume d) a f) = (torusLaw f).map (fun x => x ∘ a) := by
  have hp : Measurable (fun x : Fin N → FlatTorus d => x ∘ a) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (a i)
  rw [torusLaw, lawOfDensity_marginal a hf hm,
    Measure.map_map continuous_torusProjection.measurable
      (measurePreserving_projection (torusVolume d) a).measurable,
    torusLaw, Measure.map_map hp continuous_torusProjection.measurable]
  rfl

end JabinWang
