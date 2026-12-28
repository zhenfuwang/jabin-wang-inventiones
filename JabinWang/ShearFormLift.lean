import JabinWang.ShearSliceIntegral
import JabinWang.FormBound

/-!
# The quadratic estimate on transverse slices
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m : ℕ} {u g : Cell m → ℝ} {φ : Cell (m+1) → ℝ}

open EnergyTest

theorem slice_energy (hφ : PeriodicTest φ) (t : ℝ) (y : Cell m) :
    energy (φ ∘ atLevel t) y ≤ energy φ (atLevel t y) := by
  simp only [energy,Function.comp_apply,lengthSq,slice_partial hφ]
  rw [Fin.sum_univ_succ]
  exact add_le_add le_rfl (le_add_of_nonneg_left (sq_nonneg _))

theorem slice_cost (hφ : PeriodicTest φ) (t : ℝ) :
    cost (φ ∘ atLevel t) ≤ ∫ y, energy φ (atLevel t y) ∂torusVolume m := by
  have ht : PeriodicTest (fun x => energy φ x) := by
    refine ⟨(square_test hφ).1.add
      (ContDiff.sum fun j _ => (square_test (hφ.partial j)).1),fun z x => ?_⟩
    simp only [energy,lengthSq,hφ.2 z x,fun j => (hφ.partial j).2 z x]
  exact integral_mono (energy_integrable (slice_test hφ t))
    (slice_test ht t).integrable (slice_energy hφ t)

/-- Extending a potential by a dummy coordinate preserves its form bound. -/
theorem form_lift {C : ℝ} (h : FormBound g C) : FormBound (g ∘ transverse) C := by
  have hi := (transverse_preserving m).integrable_comp_of_integrable h.integrable
  refine ⟨h.nonneg,hi,fun φ hφ => ?_⟩
  obtain ⟨hp,he⟩ := slice_integral ((square_test hφ).integrable_mul_right hi.abs)
  obtain ⟨hq,hf⟩ := slice_integral (energy_integrable hφ)
  have hu := integral_mono hp (hq.const_mul C) (fun t => by
    simp only [Function.comp_apply,atLevel,transverse_insert]
    exact (h.test _ (slice_test hφ t)).trans
      (mul_le_mul_of_nonneg_left (slice_cost hφ t) h.nonneg))
  rw [he,integral_const_mul,hf] at hu
  exact hu

end

end Shear

end JabinWang
