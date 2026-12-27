import JabinWang.TransportMap
import JabinWang.TorusLaw
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Euclidean geodesic distance on the product torus

Flatten the k points in dimension d into k times d circle coordinates.
The Euclidean norm of all shortest displacements is between their
maximum and its product with the square root of k times d.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

abbrev EuclideanTorus (k d : ℕ) := PiLp 2 (fun _ : Fin k × Fin d => AddCircle (1 : ℝ))

variable {d k : ℕ}

def toEuclideanTorus (x : Fin k → FlatTorus d) : EuclideanTorus k d :=
  WithLp.toLp 2 (fun ij => x ij.1 ij.2)

def fromEuclideanTorus (y : EuclideanTorus k d) : Fin k → FlatTorus d :=
  fun i j => y (i, j)

theorem continuous_toEuclideanTorus : Continuous (toEuclideanTorus (d := d) (k := k)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin k × Fin d => AddCircle (1 : ℝ))).comp
  exact continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1)

theorem continuous_fromEuclideanTorus : Continuous (fromEuclideanTorus (d := d) (k := k)) :=
  continuous_pi fun i => continuous_pi fun j => PiLp.continuous_apply 2 _ (i, j)

theorem euclideanTorus_upper (x y : Fin k → FlatTorus d) :
    edist (toEuclideanTorus x) (toEuclideanTorus y) ≤
      ENNReal.ofReal (Real.sqrt (k * (d : ℝ))) * edist x y := by
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [PiLp.dist_eq_of_L2]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ : Fin k × Fin d => dist x y ^ 2) fun ij _ => ?_)).trans_eq ?_
  · exact pow_le_pow_left₀ dist_nonneg
      ((dist_le_pi_dist (x ij.1) (y ij.1) ij.2).trans (dist_le_pi_dist x y ij.1)) _
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Real.sqrt_mul (by positivity : 0 ≤ (k : ℝ) * d),
      Real.sqrt_sq dist_nonneg]

theorem euclideanTorus_lower (x y : EuclideanTorus k d) :
    edist (fromEuclideanTorus x) (fromEuclideanTorus y) ≤ edist x y :=
  edist_pi_le_iff.mpr fun i => edist_pi_le_iff.mpr fun j => PiLp.edist_apply_le x y (i, j)

variable {μ ν : Measure (Fin k → FlatTorus d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {p : ℝ}

theorem wasserstein_euclidean_le (hp : 0 < p) :
    wasserstein p (μ.map toEuclideanTorus) (ν.map toEuclideanTorus) ≤
      ENNReal.ofReal (Real.sqrt (k * (d : ℝ))) * wasserstein p μ ν :=
  wasserstein_map_le continuous_toEuclideanTorus.measurable euclideanTorus_upper hp

theorem wasserstein_le_euclidean (hp : 0 < p) :
    wasserstein p μ ν ≤ wasserstein p (μ.map toEuclideanTorus) (ν.map toEuclideanTorus) := by
  haveI : CompactSpace (EuclideanTorus k d) :=
    (PiLp.homeomorph 2 (fun _ : Fin k × Fin d => AddCircle (1 : ℝ))).symm.compactSpace
  have hm := (continuous_toEuclideanTorus (d := d) (k := k)).measurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) hm.aemeasurable
  have h := wasserstein_map_le (μ := μ.map toEuclideanTorus) (ν := ν.map toEuclideanTorus)
    (L := 1) continuous_fromEuclideanTorus.measurable
    (fun x y => by rw [one_mul]; exact euclideanTorus_lower x y) hp
  have he : (fromEuclideanTorus (d := d) (k := k)) ∘ toEuclideanTorus = id := rfl
  rw [Measure.map_map continuous_fromEuclideanTorus.measurable hm,
    Measure.map_map continuous_fromEuclideanTorus.measurable hm, he, Measure.map_id, Measure.map_id,
    one_mul] at h
  exact h

end JabinWang
