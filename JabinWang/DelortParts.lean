import JabinWang.DelortKernel
import JabinWang.SobolevAction

/-!
# The cancellation identity with a bounded weak gradient

Shifting a smooth test transfers the distributional divergence
identity to every translated kernel. Bounded approximations of both
the density and its gradient then permit passage to the limit against
each L¹ component, including an inverse-distance singularity.
-/

namespace JabinWang
open MeasureTheory Filter Finset
open scoped Topology

variable {d : ℕ} {K : Fin d → Cell d → ℝ} {D r : Cell d → ℝ}
  {G : Fin d → Cell d → ℝ} {R H : ℝ}

namespace KernelDensity
variable {ι : Type*} {κ : CellAction d ι} {i : ι} {k : Cell d → ℝ}

theorem shift_test (h : KernelDensity κ i k) {φ : Cell d → ℝ}
    (hφ : PeriodicTest φ) (z : Cell d) :
    (∫ x, k (x - z) * φ x ∂torusVolume d) = ∫ x, k x * φ (x + z) ∂torusVolume d := by
  have hp (b : Fin d → ℤ) :
      Function.Periodic (fun x => k (x - z) * φ x) (fun j => (b j : ℝ)) := by
    intro x
    simp only [add_sub_right_comm x _ z, h.periodic b (x - z), hφ.2 b x]
  rw [← integral_cell_shift hp z]
  simp only [add_sub_cancel_right]

theorem shifted_limit (h : KernelDensity κ i k) (hr : LocallyIntegrable r volume)
    (hb : ∀ x, |r x| ≤ R) (z : Cell d) :
    Tendsto (fun n => ∫ x, k (x - z) * smoothSeq volume r n x ∂torusVolume d) atTop
      (𝓝 (∫ x, k (x - z) * r x ∂torusVolume d)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖k (x - z)‖ * R)
    (fun n => (h.right z).aestronglyMeasurable.mul
      (smoothSeq_smooth hr n).continuous.aestronglyMeasurable)
    ((h.right z).norm.mul_const R) (fun n => ae_of_all _ fun x => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (smoothSeq_bound hb n _) (norm_nonneg _)
  · filter_upwards [show ∀ᵐ x ∂torusVolume d, Tendsto (fun n => smoothSeq volume r n x)
        atTop (𝓝 (r x)) from ae_restrict_of_ae (smoothSeq_ae hr)] with x hx
    exact hx.const_mul _

end KernelDensity

theorem IntegrableKernel.shifted_parts (h : IntegrableKernel K D) {φ : Cell d → ℝ}
    (hφ : PeriodicTest φ) (z : Cell d) :
    (∫ x, D (x - z) * φ x ∂torusVolume d) =
      -(∑ j, ∫ x, K j (x - z) * cellPartial j φ x ∂torusVolume d) := by
  rw [h.divergence.shift_test hφ, ← h.divergence.action _ (hφ.shift z)]
  unfold kernelDiv functionKernel
  simp_rw [cellPartial_shift]
  exact congrArg Neg.neg (sum_congr rfl fun j _ =>
    ((h.density j).shift_test (hφ.partial j) z).symm)

theorem IntegrableKernel.weak_parts (h : IntegrableKernel K D)
    (hr : TorusW11 r G) (hb : ∀ x, |r x| ≤ R) (hg : ∀ j x, |G j x| ≤ H) (z : Cell d) :
    (∫ x, D (x - z) * r x ∂torusVolume d) =
      -(∑ j, ∫ x, K j (x - z) * G j x ∂torusVolume d) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (h.divergence.shifted_limit hr.locally_integrable hb z)
    (tendsto_finset_sum univ fun j _ =>
      (h.density j).shifted_limit (hr.local_grad j) (hg j) z).neg ?_
  refine Eventually.of_forall fun n => ?_
  simpa only [hr.test_grad] using h.shifted_parts (hr.test n) z

end JabinWang
