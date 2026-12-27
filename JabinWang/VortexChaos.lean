import JabinWang.Theorem1Vortex
import JabinWang.ProductChaos
import JabinWang.InitialInequality

/-!
# The vortex equation and propagation of chaos from product initial data
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N : ℕ} {T σ c α : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell 2 → E} {f : Cell 2 → ℝ} {R : Fin 2 → Cell 2 → ℝ} {r v : ℝ → Cell 2 → ℝ}

/-- A single gradient realizes both formulations of the interaction.
The ordinary pair integrals are available for every positive particle
count, even though the Biot–Savart kernel may fail to be square integrable. -/
theorem InitialFamily.vortex_solution
    {p : ∀ N : ℕ, (Fin N → Cell 2) → ℝ} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ}
    {τ : ℕ → ℝ} (e : OrthonormalBasis (Fin 2) ℝ E)
    {Regular : (ℝ → Cell 2 → ℝ) → Prop}
    (h : InitialFamily p ρ r v e F f (functionKernel (biotSavart α R)) T σ c τ Regular)
    (hR : Vortex.Correction R) (hF : BoundedDivergence F f e) (hn : 0 < N) (ht : 0 < τ N) :
    ∃ w, Proposition1Solution (p N) (ρ N) w e F f (functionKernel (biotSavart α R)) (τ N) (τ N) T ∧
      FunctionEntropySolution (ρ N) w e F f (biotSavart α R) 0 (τ N) T := by
  obtain ⟨w,hw⟩ := h.solution N hn
  have h0 := (h.initial_kl h.time.le hn hw.toProbabilityData).1.mp (h.initialKL_finite hn)
  exact ⟨w,hw,(biotSavart_entropy_iff h.time ht e hR hF h0).mpr hw.toCompactEntropySolution⟩

/-- Corollary 1 for the viscous vortex system with equal diffusivities.
Only the reference PDE and its data are inputs. -/
theorem corollary1_biot_savart (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin 2) ℝ E) (hR : Vortex.Correction R)
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume 2))
    (hr : TorusReference r T c) (heq : FunctionFluxEquation (biotSavart α R) F r e σ T) :
    let K := functionKernel (biotSavart α R)
    let C := Real.exp (FirstOrder.quadraticGrowth K σ c (FirstOrder.size r T) * T) - 1
    ∃ v ρ, InitialFamily (fun N => productDensity N (r 0)) ρ r v e F f K T σ c (fun _ => σ) ∧
      (∀ N, 0 < N →
        (∃ w, FunctionEntropySolution (ρ N) w e F f (biotSavart α R) 0 σ T) ∧
        intervalKL (ρ N) v T ≤ ENNReal.ofReal (C / N) ∧
        ∀ k, 0 < k → intervalMarginalError k (ρ N) v T ≤
          ENNReal.ofReal (Real.sqrt (2 * k * C) / Real.sqrt N)) ∧
      (∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
          Tendsto (fun N => intervalMarginalError (m N) (ρ N) v T) atTop (𝓝 0)) := by
  intro K C
  have hf := (functionFlux_iff_compact (hR.biot_integrable α).density hT.le
    (hr.data (referenceExponent_mem 2)).1).mp heq
  obtain ⟨v,ρ,h,hu,hm⟩ := corollary1_product_equal hT hσ hc e (hR.biot_mem α)
    (hR.biot_divergence α).div_mem hF hb hr hf
  refine ⟨v,ρ,h,fun N hn => ⟨?_,hu N hn⟩,hm⟩
  obtain ⟨w,_,hw⟩ := h.vortex_solution e hR hF hn hσ
  exact ⟨w,hw⟩

end JabinWang
