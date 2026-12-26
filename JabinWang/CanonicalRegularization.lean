import JabinWang.SmoothDistribution
import JabinWang.KernelConvergence
import JabinWang.BoundedKernel

/-!
# The canonical mollifiers are admissible smooth approximations

The kernel represented by the regularized components acts by smoothing
the test. This is also true after taking the divergence. In particular
the sum of the two negative Sobolev norms never increases.
-/

namespace JabinWang
open MeasureTheory Finset Filter
open scoped Topology

variable {d : ℕ} {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ}
  {U : Fin d → Cell d → ℝ} {B : ℝ} {φ : Cell d → ℝ}

/-- A sequence of smooth kernels converging on periodic tests, with
a uniform bound in exactly the two norms used in Theorem 1. -/
structure SmoothKernelApproximation (L : ℕ → Fin d → Cell d → ℝ)
    (κ : KernelDistribution d) : Prop where
  smooth : ∀ n j, PeriodicTest (L n j)
  convergence : KernelConvergence (fun n => functionKernel (L n)) κ

/-- The smooth functions obtained by applying the kernel to translated bumps. -/
noncomputable def regularizedKernel (κ : KernelDistribution d) (n : ℕ) (i : Fin d) : Cell d → ℝ :=
  regularizedAction κ i n

namespace KernelSplit

theorem smooth_kernel (h : KernelSplit κ W U B) (n : ℕ) (a : Fin d) :
    PeriodicTest (regularizedKernel κ n a) := by
  have hu := smoothSeq_potential (h.vector_meas a) (h.vector_per a) (h.vector_bound a) n
  have hv := classicalDivergence_test (fun j =>
    smoothSeq_potential (h.matrix_meas a j) (h.matrix_per a j) (h.matrix_bound a j) n)
  rw [regularizedKernel, funext (h.regularized a n)]
  exact ⟨hu.1.add hv.1, fun b x => congrArg₂ (· + ·) (hu.2 b x) (hv.2 b x)⟩

theorem smooth_action (h : KernelSplit κ W U B) (n : ℕ) (a : Fin d)
    (φ : Cell d → ℝ) (hφ : PeriodicTest φ) :
    functionKernel (regularizedKernel κ n) a φ = κ a (smoothSeq volume φ n) := by
  have hu := smoothSeq_potential (h.vector_meas a) (h.vector_per a) (h.vector_bound a) n
  have hv (j) := smoothSeq_potential (h.matrix_meas a j) (h.matrix_per a j) (h.matrix_bound a j) n
  have hui : Integrable (U a) (torusVolume d) :=
    Integrable.of_bound (h.vector_meas a).aestronglyMeasurable B (ae_of_all _ (h.vector_bound a))
  have hvi (j) : Integrable (W a j) (torusVolume d) :=
    Integrable.of_bound (h.matrix_meas a j).aestronglyMeasurable B (ae_of_all _ (h.matrix_bound a j))
  have hi (j) (_ : j ∈ univ) := hφ.integrable_mul_right ((hv j).partial j).integrable
  rw [h.action a _ (hφ.w11.test n)]
  simp only [functionKernel, regularizedKernel, h.regularized, add_mul, sum_mul, hφ.w11.test_grad]
  rw [integral_add (hφ.integrable_mul_right hu.integrable) (integrable_finset_sum _ hi),
    integral_finset_sum _ hi, smoothSeq_torus_swap hui (h.vector_per a) hφ.integrable hφ.2]
  simp only [fun j => (hv j).parts hφ j, sum_neg_distrib, sub_eq_add_neg]
  congr 1
  · exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  · refine congrArg Neg.neg (sum_congr rfl fun j _ => ?_)
    rw [smoothSeq_torus_swap (hvi j) (h.matrix_per a j) (hφ.partial j).integrable (hφ.partial j).2]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem smooth_divergence (h : KernelSplit κ W U B) (n : ℕ) (a : Unit)
    (φ : Cell d → ℝ) (hφ : PeriodicTest φ) :
    kernelDiv (functionKernel (regularizedKernel κ n)) a φ =
      kernelDiv κ a (smoothSeq volume φ n) := by
  simp only [kernelDiv, fun j => h.smooth_action n j _ (hφ.partial j), hφ.w11.test_grad]

end KernelSplit

theorem regularizedKernel_norm (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (n : ℕ) :
    kernelNorm (functionKernel (regularizedKernel κ n)) ≤ kernelNorm κ := by
  have h := kernelSplit_chosen hk hd
  exact add_le_add (hk.smooth n (h.smooth_action n)).2 (hd.smooth n (h.smooth_divergence n)).2

theorem regularizedKernel_approximation (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    SmoothKernelApproximation (regularizedKernel κ) κ := by
  have h := kernelSplit_chosen hk hd
  have ha := hk.smooth_convergence h.smooth_action
  exact ⟨h.smooth_kernel, fun n => ⟨ha.terms n, (hd.smooth n (h.smooth_divergence n)).1⟩,
    ⟨hk, hd⟩, ⟨kernelNorm κ, regularizedKernel_norm hk hd⟩, ha.tests⟩

end JabinWang
