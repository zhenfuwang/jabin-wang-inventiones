import Checks.ShearCompressible

/-!
# A compressible example beyond longitudinally uniform initial data
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section

variable {N : ℕ} {T σ b : ℝ}

theorem modulated_data (hN : 0 < N) (hb : 1 / 2 ≤ b) (hd : b < 3) :
    let p := tilted N 3 b
    FiniteEntropyDensity (base N 3) p ∧ ExchangeableDensity (torusVolume 4) p ∧
    ¬ Lifted p ∧ ∀ i : Fin N, ¬ Integrable (fun x => ‖drift (x i)‖)
      (lawOfDensity (base N 3) p) := by
  have hb₀ : 0 ≤ b := by linarith
  have hd' : b < (↑(3:ℕ) : ℝ) := by simpa using hd
  have hm : 0 < 3 := by decide
  refine ⟨(tilted_finite hN hm hb₀ hd').1,tilted_symmetric _ _ _,
    tilted_not_lifted hN hm hb₀ hd',fun i hi => ?_⟩
  have h := (tilted_speed hm (by norm_num : 0 ≤ (5:ℝ)/2) hb₀ hd' one_pos basis.orthonormal i).mp hi
  push_cast at h
  linarith

theorem modulated_thresholds (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (hb : 0 ≤ b) (hd : b < 3) :
    let p := tilted N 3 b
    ((∃ ρ w, Solution p ρ w basis (profile 1 (5/2)) interaction σ σ T) ↔ b < 5/2) ∧
    ((∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ basis drift interaction σ T ∧
      ρ 0 =ᵐ[base N 3] p) ↔ b < 5/2) ∧
    (NoFlow (m := 3) basis drift interaction p ↔ 5/2 ≤ b) := by
  have hd' : b < (↑(3:ℕ) : ℝ) := by simpa using hd
  obtain ⟨hk,hdiv,hp⟩ := admissible_kernel
  have h := tilted_threshold hN (by decide : 2 < 3) hb hd'
    (by norm_num : 0 ≤ (5:ℝ)/2) (by norm_num) one_pos hT hσ le_rfl basis hk hdiv hp
  refine ⟨h.1.trans ?_,h.2.2.1.trans ?_,h.2.2.2.trans ?_⟩ <;>
    push_cast <;> constructor <;> intro <;> linarith

/-- Only the exponent of the initial bias changes. Both laws have
infinite initial speed, and the same compressible kernel is used. -/
theorem modulated_example (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) :
    ¬ DivergenceFreeKernel interaction ∧ ¬ FieldMultiplier drift basis ∧
    ¬ Lifted (tilted N 3 2) ∧ ¬ Lifted (tilted N 3 (5/2)) ∧
    NoFlow (m := 3) basis drift interaction (tilted N 3 (5/2)) ∧
    ∃ (ρ : ℝ → State N 3 → ℝ) (w : Fin N → Slab N 3 → E),
      Proposition1Solution (tilted N 3 2) ρ w basis drift 0 interaction σ σ T ∧
      ParticleCurrent ρ drift T ∧ Theorem1 ρ (fun _ _ => 1) basis drift 0 interaction T σ σ 1 ∧
      ∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume 4) (ρ s) := by
  have h₂ := modulated_thresholds (b := 2) hN hT hσ (by norm_num) (by norm_num)
  have h₅ := modulated_thresholds (b := 5/2) hN hT hσ (by norm_num) (by norm_num)
  obtain ⟨ρ,w,h⟩ := h₂.1.mpr (by norm_num)
  exact ⟨compressible,rough.1,
    (modulated_data (b := 2) hN (by norm_num) (by norm_num)).2.2.1,
    (modulated_data (b := 5/2) hN (by norm_num) (by norm_num)).2.2.1,
    h₅.2.2.mpr le_rfl,ρ,w,h.toProposition1Solution,h.current,h.uniform,
    h.symmetric (tilted_symmetric _ _ _)⟩

end

end Checks.ShearBoundary

end JabinWang
