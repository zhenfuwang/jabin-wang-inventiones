import JabinWang.GradientMorrey
import JabinWang.GradientIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Convergence of the full spatial derivative in operator norm
-/

namespace JabinWang

open MeasureTheory Filter Set SobolevTrace
open scoped ENNReal Topology RealInnerProductSpace

namespace ContinuousGradient

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {j : Fin d}

open Morrey

/-- The spatial derivative assembled from the canonical coordinates. -/
noncomputable def differential (v : ℝ → Cell d → ℝ) (s : ℝ) (x : Cell d) : Cell d →L[ℝ] ℝ :=
  ∑ i : Fin d, canonicalGrad v s i x • ContinuousLinearMap.proj i

theorem single (v : ℝ → Cell d → ℝ) (s : ℝ) (x : Cell d) (j : Fin d) :
    differential v s x (Pi.single j 1) = canonicalGrad v s j x := by
  simp [differential, ContinuousLinearMap.sum_apply, Pi.single_apply]

theorem joint (hv : TraceReference v T c) (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc 0 T, Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M) (j : Fin d) :
    ContinuousOn (fun z : ℝ × Cell d => canonicalGrad v z.1 j z.2) (Icc 0 T ×ˢ univ) :=
  (uniform hM h j).continuousOn (Eventually.of_forall fun n =>
    smoothed hv (by simp) h j (dyadicScale d n))

theorem continuous_differential (hv : TraceReference v T c) (hM : 0 ≤ M)
    (h : ∀ s ∈ Icc 0 T, Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M) :
    ContinuousOn (Function.uncurry (differential v)) (Icc 0 T ×ˢ univ) := by
  unfold Function.uncurry differential
  exact continuousOn_finset_sum _ fun j _ => (joint hv hM h j).smul continuousOn_const

private theorem coordinate_bound {A : Cell d →L[ℝ] ℝ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ j, ‖A (Pi.single j 1)‖ ≤ B) : ‖A‖ ≤ d * B := by
  refine A.opNorm_le_bound (by positivity) fun x => ?_
  have he : ∑ j : Fin d, x j • (Pi.single j 1 : Cell d) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    ‖A x‖ = ‖∑ j : Fin d, x j • A (Pi.single j 1)‖ := by
      conv_lhs => rw [← he]
      simp only [map_sum, map_smul]
    _ ≤ ∑ _j : Fin d, ‖x‖ * B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm x j) (h j) (norm_nonneg _) (norm_nonneg _)
    _ = d * B * ‖x‖ := by simp [mul_comm, mul_left_comm, mul_assoc]

theorem uniform_derivative (hM : 0 ≤ M) (h : Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M) :
    TendstoUniformly (fun n => fderiv ℝ (regularize (v s) n)) (differential v s) atTop := by
  have hinc := increment_nonneg d (scale_pos d M).le 0
  have ht : Tendsto (fun n : ℕ => (d : ℝ) * (2 * increment d (scale d M) 0 / 2^n))
      atTop (𝓝 0) := by
    simpa using (geometric_zero (increment d (scale d M) 0)).const_mul (d : ℝ)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro x
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (coordinate_bound (by positivity) ?_) hn
  intro i
  have hf := cell h.value
  have hg := cell (h.gradient i)
  have hw := (h.first i).weak_L1 hf.periodic hf.first.1 hg.periodic hg.first.1
  rw [ContinuousLinearMap.sub_apply, single, regularize, hw.smoothSeq hf.local]
  rw [← dist_eq_norm]
  exact approximation hM h i n x

end ContinuousGradient

end JabinWang
