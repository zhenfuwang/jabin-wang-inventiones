import JabinWang.Theorem1Lorentz
import JabinWang.VortexLorentz
import JabinWang.VortexSquare
import Checks.VortexHeat

/-!
# Rechecking the heat example using Proposition 2

The field lies at the weak L² endpoint. Apply both versions of
Theorem 1 using its distribution function and the divergence identity.
-/

namespace JabinWang.Checks.VortexHeat
open MeasureTheory Set Vortex

theorem weak_only {R : Fin 2 → Cell 2 → ℝ} {α : ℝ} (h : Correction R) (hα : α ≠ 0) :
    ∃ B, LorentzKernel (biotSavart α R) 0 B 1 ∧
      ∀ i, ¬ MemLp (biotSavart α R i) 2 (torusVolume 2) := by
  obtain ⟨B, hb⟩ := h.lorentz α
  exact ⟨B, hb, fun i => h.not_memLp hα i le_rfl⟩

theorem lorentz_estimate {N : ℕ} {σ σN t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (hσ : 0 < σ) (hσN : σ ≤ σN) :
    let F := shearField singularProfile
    let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
    let r := heatProfile σ
    Theorem1 p r shearBasis F 0 K t σ σN (1 / 2) ∧
    FunctionEstimate p r 0 shearBasis F 0 (cutoffKernel 1) 0 t σ σN (1 / 2) := by
  intro F p r
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hF := (singularShear_current N).1
  have hr := (heat_reference hσ t).regularity ht.le
  obtain ⟨_, hk, _⟩ := weak_only (cutoff_correction 1) (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨_, _, heq, hw, _, he, hs, _⟩ := estimate hN ht hσ hσN
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  exact ⟨theorem1_lorentz (by decide) hN ht hσ hσN hc e hk hF hr heq
      ⟨0, hw.toCompactEntropySolution⟩,
    theorem1_lorentz_functions (by decide) hN ht hσ hσN hc e hk hF hr he hs⟩

end JabinWang.Checks.VortexHeat
