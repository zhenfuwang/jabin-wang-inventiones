import Checks.LacunaryHeat

/-!
# Closing the heat equation under the uniformly summable modes
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.Lacunary

variable {T t σ τ B C : ℝ} {n m : ℕ} {φ : ℝ × Cell 2 → ℝ} {ψ : Cell 2 → ℝ}


open SingularFlow

theorem slab (hT : 0 ≤ T) (hφ : Continuous φ) :
    (∫ z, φ z ∂(volume.restrict (uIoc 0 T)).prod (torusVolume 2)) =
      ∫ s in (0 : ℝ)..T, ∫ x, φ (s,x) ∂torusVolume 2 := by
  rw [integral_prod _ (continuous_cell_time_integrable hφ hT), uIoc_of_le hT,
    intervalIntegral.integral_of_le hT]

theorem heat (hσ : 0 ≤ σ) (hT : 0 ≤ T) (hφ : ContDiff ℝ ∞ φ) (hper : SpacePeriodic φ)
    (hend : ∀ x, φ (T,x) = 0) :
    (∫ s in (0 : ℝ)..T, ∫ x, density σ s x * backward σ φ (s,x) ∂torusVolume 2) =
      -(∫ x, density σ 0 x * φ (0,x) ∂torusVolume 2) := by
  have hb := backward_continuous hφ σ
  have ha := pairing (z := id) measurable_id (continuous_cell_time_integrable hb hT) hσ
  have ht := (cell_pairing hσ 0 (periodic_slice hφ hper 0).integrable).neg
  dsimp only [id_eq] at ha
  have hu (n : ℕ) := slab hT ((mode_continuous σ n).mul hb)
  have hv := slab hT ((continuous hσ).mul hb)
  simp only [Function.uncurry] at hv
  simp only [hu, hv, slab hT hb, mode_heat hT hφ hper hend, unit_heat hT hφ hper hend] at ha
  have he := ha.unique ht
  linarith

end Checks.Lacunary

end JabinWang
