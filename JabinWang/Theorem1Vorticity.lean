import JabinWang.VorticityEquation
import JabinWang.VortexChaos

/-!
# Theorem 1 and Corollary 1 directly for the vorticity equation
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Filter Set Inviscid
open scoped Topology ContDiff

noncomputable section

variable {r : ℝ → Cell 2 → ℝ} {T σ Γ c M s : ℝ} {φ : ℝ × Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {N : ℕ} {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → E} {σN : ℝ}

theorem no_external_field (e : Fin 2 → E) : BoundedDivergence (0 : Cell 2 → E) 0 e := by
  refine ⟨stronglyMeasurable_const, fun _ _ => rfl, measurable_const, fun _ _ => rfl,
    MemLp.zero, fun ψ _ => ?_⟩
  simp

theorem functionFlux (hT : 0 ≤ T) (e : OrthonormalBasis (Fin 2) ℝ E)
    (hr : TorusReference r T c) (heq : Equation4 Γ r σ T) :
    FunctionFluxEquation (biot Γ) 0 r e σ T := by
  obtain ⟨_, _, hs⟩ := (hr.data (referenceExponent_mem 2)).1.spatial
  exact (equation4_iff_functionFlux hT e hs).mp heq

/-- Closed-time estimate with ordinary pair integrals. The circulation
specifies the interaction completely. -/
theorem theorem1_vorticity (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hσN : σ ≤ σN)
    (hc : 0 < c) (e : OrthonormalBasis (Fin 2) ℝ E) (hr : TorusReference r T c)
    (heq : Equation4 Γ r σ T)
    (hsol : FunctionEntropySolution ρ w e 0 0 (biot Γ) 0 σN T) :
    FunctionEstimate ρ r w e 0 0 (biot Γ) 0 T σ σN c :=
  theorem1_biot_savart_functions hN hT hσ hσN hc e (isCorrection (Γ / (2 * Real.pi)))
    (no_external_field e) hr (functionFlux hT.le e hr heq) hsol

/-- The same estimate starting from the distributional entropy solution. -/
theorem theorem1_vorticity_weak (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hσN : σ ≤ σN)
    (hc : 0 < c) (e : OrthonormalBasis (Fin 2) ℝ E) (hr : TorusReference r T c)
    (heq : Equation4 Γ r σ T)
    (hsol : EntropySolution ρ e 0 0 (functionKernel (biot Γ)) σN T) :
    Theorem1 ρ r e 0 0 (functionKernel (biot Γ)) T σ σN c := by
  have hf := (functionFlux_iff_compact (biot_integrable Γ).density hT.le
    (hr.data (referenceExponent_mem 2)).1).mp (functionFlux hT.le e hr heq)
  exact theorem1_biot_savart hN hT hσ hσN hc e (isCorrection (Γ / (2 * Real.pi)))
    (no_external_field e) hr hf hsol

/-- Product initial data produce a particle family for all positive N.
No correction, particle law or spatial derivative field is supplied. -/
theorem corollary1_vorticity (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin 2) ℝ E) (hr : TorusReference r T c)
    (heq : Equation4 Γ r σ T) :
    let K := functionKernel (biot Γ)
    let C := Real.exp (FirstOrder.quadraticGrowth K σ c (FirstOrder.size r T) * T) - 1
    ∃ v ρ, InitialFamily (fun N => productDensity N (r 0)) ρ r v e 0 0 K T σ c (fun _ => σ) ∧
      (∀ N, 0 < N →
        (∃ w, FunctionEntropySolution (ρ N) w e 0 0 (biot Γ) 0 σ T) ∧
        intervalKL (ρ N) v T ≤ ENNReal.ofReal (C / N) ∧
        ∀ k, 0 < k → intervalMarginalError k (ρ N) v T ≤
          ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N)) ∧
      (∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
          Tendsto (fun N => intervalMarginalError (m N) (ρ N) v T) atTop (𝓝 0)) :=
  corollary1_biot_savart hT hσ hc e (isCorrection (Γ / (2 * Real.pi)))
    (no_external_field e) MemLp.zero hr (functionFlux hT.le e hr heq)

end

end SquareGreen

end JabinWang
