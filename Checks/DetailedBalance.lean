import Checks.StationaryDensity
import JabinWang.FunctionKernel
import JabinWang.FunctionEstimate

/-!
# Exact entropy balance for correlated stationary solutions

At unit diffusivity the score of the reversible density equals the
empirical drift. In (8) the integrated divergence must therefore be
minus the full Fisher information. This tests the sign and the
normalization before any entropy estimate is applied.
-/

namespace JabinWang.Checks
open MeasureTheory Set Finset InteractionFields
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : (Fin N → Cell d) → ℝ} {e : Fin d → E} {K : Fin d → Cell d → ℝ} {B : ℝ}

/-- Pointwise zero probability current in the stationary equation. -/
structure DetailedBalance (p : (Fin N → Cell d) → ℝ) (K : Fin d → Cell d → ℝ)
    (B : ℝ) : Prop extends StationaryDensity p where
  split : KernelSplit (functionKernel K) 0 K B
  balance : ∀ i j x, jointPartial i j p x = p x * particleRow (K j) i (0, x)

namespace DetailedBalance

theorem score (h : DetailedBalance p K B) (e : Fin d → E) :
    densityScore (fun _ => p) (configurationTest e p).grad =
      empiricalPotential e (kernelFields 0 K 0 0) := by
  funext i z
  change (p z.2)⁻¹ • (∑ j, jointPartial i j p z.2 • e j) =
    ∑ j, particleRow (K j) i z • e j
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [h.balance, smul_smul, inv_mul_cancel_left₀ (h.positive _).ne']
  rfl

theorem divergence (h : DetailedBalance p K B) (he : Orthonormal ℝ e) {s : ℝ} (hs : 0 ≤ s) :
    let μ := particleLaw (Measure.pi fun _ : Fin N => torusVolume d) (fun _ => p) s
    kernelParticleDivergence μ (functionKernel K) =
      -scoreEnergy μ (densityScore (fun _ => p) (configurationTest e p).grad) := by
  intro μ
  haveI : IsFiniteMeasure μ := particleLaw_finite
    (h.test.1.continuous.measurable.comp measurable_snd) (fun _ x => (h.positive x).le)
    (fun _ _ => h.mass)
  have ha : RelativeAC μ := fun i l hil => relative_ae_particleLaw (fun _ => p) s i l hil
  obtain ⟨hu, hw⟩ := (h.testing he s).coordinates he (right_mem_Icc.mpr hs) (h.fisher e s)
  rw [h.split.divergence_eq ha hu hw, ← h.score e]
  simp only [scoreCross, real_inner_self_eq_norm_sq, scoreEnergy]

theorem dissipation (h : DetailedBalance p K B) (he : Orthonormal ℝ e) {s : ℝ} (hs : 0 ≤ s) :
    KernelDissipation (fun _ => p) (configurationTest e p).grad 0 (functionKernel K) 1 s := by
  have ht := h.testing he s
  have hd := h.divergence he hs
  dsimp only at hd
  rw [scoreEnergy_densityScore ht.measurable ht.nonneg] at hd
  simp [KernelDissipation, hd, liftSum]

end DetailedBalance
end JabinWang.Checks
