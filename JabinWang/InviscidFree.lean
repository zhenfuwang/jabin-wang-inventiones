import JabinWang.Theorem2Joint
import JabinWang.Noninteracting

/-!
# The noninteracting limit of the shifted estimate

At zero interaction the finite-particle correction cancels exactly.
In particular a common initial law gives an error proportional to
elapsed time even when the reference diffusivity vanishes.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

theorem kernel_zero (d : ℕ) : functionKernel (0 : Fin d → Cell d → ℝ) = 0 := by
  funext i φ
  simp [functionKernel]

theorem integrable_zero (d : ℕ) : IntegrableKernel (0 : Fin d → Cell d → ℝ) 0 := by
  refine ⟨fun _ => measurable_const, fun _ _ _ => rfl, fun _ => integrable_const _,
    measurable_const, fun _ _ => rfl, integrable_const _, fun φ _ => ?_⟩
  simp [kernel_zero, kernelDiv]

theorem Estimate.free {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
    {M σ τ G t : ℝ} (h : Estimate ρ r M 0 σ τ G t) (hN : 0 < N) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleKL (torusVolume d) (ρ s) (r s) ≤ particleKL (torusVolume d) (ρ 0) (r 0) +
        ENNReal.ofReal (mismatch σ τ * G ^ 2 * s) := by
  have hfin : (1 : ℝ≥0∞) / N ≠ ∞ :=
    (ENNReal.div_lt_top ENNReal.one_ne_top (by exact_mod_cast hN.ne')).ne
  filter_upwards [h] with s hs
  apply ENNReal.le_of_add_le_add_right hfin
  rw [add_right_comm _ (ENNReal.ofReal _)]
  simpa using hs

theorem mismatch_zero (τ : ℝ) : mismatch 0 τ = τ / 4 := by
  by_cases h : τ = 0
  · simp [h, mismatch]
  unfold mismatch
  field_simp
  ring

end JabinWang.Inviscid
