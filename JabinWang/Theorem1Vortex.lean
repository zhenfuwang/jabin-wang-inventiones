import JabinWang.BiotSavart
import JabinWang.Theorem1Functions
import JabinWang.ShearInteraction
import JabinWang.AbsoluteInteraction

/-!
# Theorem 1 for the two-dimensional viscous vortex interaction

The regular correction carries the mean normalization of the torus
velocity. The singular part is fixed explicitly. The statements use
both the distributional formulation and the ordinary integral of the
pair interaction, with no additional assumption at the diagonal.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell 2) → ℝ} {r : ℝ → Cell 2 → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → E}
  {R : Fin 2 → Cell 2 → ℝ} {F : Cell 2 → E} {f : Cell 2 → ℝ} {t σ σN c α : ℝ}

theorem biotSavart_entropy_iff
    (ht : 0 < t) (hσN : 0 < σN) (e : OrthonormalBasis (Fin 2) ℝ E)
    (hR : Vortex.Correction R) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume 2) (ρ 0) ≠ ∞) :
    FunctionEntropySolution ρ w e F f (biotSavart α R) 0 σN t ↔
      CompactEntropySolution ρ w e F f (functionKernel (biotSavart α R)) σN t :=
  functionEntropySolution_iff_compact ht hσN e (hR.biot_integrable α) (hR.biot_mem α)
    (hR.biot_divergence α).div_mem hF (hR.biot_absolute α) (absolutePotential_zero 2) h0

theorem theorem1_biot_savart
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin 2) ℝ E) (hR : Vortex.Correction R)
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation (functionKernel (biotSavart α R)) F r e σ t)
    (hsol : EntropySolution ρ e F f (functionKernel (biotSavart α R)) σN t) :
    Theorem1 ρ r e F f (functionKernel (biotSavart α R)) t σ σN c :=
  theorem1_compact hN ht hσ hσN hc e (hR.biot_mem α) (hR.biot_divergence α).div_mem
    hF hr heq hsol

theorem theorem1_biot_savart_functions
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin 2) ℝ E) (hR : Vortex.Correction R)
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : FunctionFluxEquation (biotSavart α R) F r e σ t)
    (hsol : FunctionEntropySolution ρ w e F f (biotSavart α R) 0 σN t) :
    FunctionEstimate ρ r w e F f (biotSavart α R) 0 t σ σN c :=
  theorem1_functions hN ht hσ hσN hc e (hR.biot_integrable α) (hR.biot_mem α)
    (hR.biot_divergence α).div_mem hF hr heq hsol

end JabinWang
