import Checks.LineNorm
import JabinWang.Lemma4Sobolev

/-!
# A bounded velocity with a line measure in its divergence
-/

namespace JabinWang
open MeasureTheory Filter Set Real FirstOrder
open scoped ENNReal Topology RealInnerProductSpace

namespace Checks.Jump
noncomputable section

/-- The first row of the bounded potential for the line interaction. -/
def velocity : Fin 2 → Cell 2 → ℝ := lineKernel_frobenius_size.choose 0

def kernel : KernelDistribution 2 := functionKernel velocity

theorem bounded : BoundedKernelDensity kernel velocity (1/2) := by
  have h := lineKernel_frobenius_size.choose_spec
  refine boundedKernelDensity_of_function h.nonneg (h.measurable 0) (h.periodic 0) ?_
  filter_upwards with x
  have hb := h.bound x
  rw [Fin.sum_univ_two] at hb
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hb

theorem divergence {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) :
    kernelDiv kernel () φ = lineKernel 0 φ :=
  (lineKernel_frobenius_size.choose_spec.action 0 φ hφ).symm

theorem singular : ¬ ∃ f, KernelDensity (kernelDiv kernel) () f := by
  rintro ⟨f,hf⟩
  exact lineKernel_not_integrable ⟨f,hf.integrable,
    fun φ hφ => (divergence hφ).symm.trans (hf.action φ hφ)⟩

theorem divergence_norm : frobeniusNegativeNorm (kernelDiv kernel) = 1/2 := by
  obtain ⟨L,hL⟩ := bounded.vector_diagonal
  have hd : NegSobolev (kernelDiv kernel) := ⟨_,hL.div_size.choose_spec.size⟩
  refine le_antisymm hL.div_size.norm_le (le_trans ?_ hd.frobenius_bounds.1)
  have hm : 1 ≤ negativeNorm (kernelDiv kernel) * 2 := by
    refine le_of_tendsto lineKernel_limit (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← divergence (linePeak_test n)]
    exact (le_abs_self _).trans ((hd.test_bound () (linePeak_test n)).trans
      (mul_le_mul_of_nonneg_left (linePeak_variation n) (negativeNorm_nonneg _)))
  linarith only [hm]

theorem regularized_divergence (n : ℕ) :
    regularizedAction (kernelDiv kernel) () n = regularizedKernel lineKernel n 0 := by
  funext x
  apply divergence
  exact periodized_smooth
    ((smallBump (Cell 2) n).contDiff_normed.comp (contDiff_const.sub contDiff_id))
    (((smallBump (Cell 2) n).hasCompactSupport_normed (μ := volume)).comp_homeomorph
      (Homeomorph.subLeft x))

end
end Checks.Jump
end JabinWang
