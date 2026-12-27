import JabinWang.LorentzKernel
import JabinWang.Theorem1Functions
import JabinWang.AbsoluteInteraction

/-!
# Theorem 1 from the tail hypothesis of Proposition 2

The distributional estimate only requires a weak Lᵈ velocity and a
negative Sobolev bound for its divergence. If both the velocity and
the divergence have weak Lᵈ densities, one may instead use ordinary
integrals in the weak equations and the entropy inequality.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {K : Fin d → Cell d → ℝ} {D : Cell d → ℝ} {F : Cell d → E} {f : Cell d → ℝ}
  {t σ σN c B L : ℝ}

theorem theorem1_weak_ld
    (hd : 1 < d) (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : ∀ i, LorentzBound (torusVolume d) d (K i) B)
    (hm : ∀ i, (∫ x, K i x ∂torusVolume d) = 0)
    (hD : NegSobolev (kernelDiv (functionKernel K)))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation (functionKernel K) F r e σ t)
    (hsol : EntropySolution ρ e F f (functionKernel K) σN t) :
    Theorem1 ρ r e F f (functionKernel K) t σ σN c :=
  theorem1_compact hN ht hσ hσN hc e (proposition2 hd hk hm) hD hF hr heq hsol

theorem lorentz_entropy_iff
    (hd : 1 < d) (ht : 0 < t) (hσN : 0 < σN) (e : OrthonormalBasis (Fin d) ℝ E)
    (hK : LorentzKernel K D B L) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    FunctionEntropySolution ρ w e F f K D σN t ↔
      CompactEntropySolution ρ w e F f (functionKernel K) σN t :=
  functionEntropySolution_iff_compact ht hσN e (hK.integrable hd) (hK.mem hd) (hK.div_mem hd)
    hF (fun i => (hK.velocity i).absolutePotential hd) (hK.divergence.absolutePotential hd) h0

theorem theorem1_lorentz
    (hd : 1 < d) (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E) (hK : LorentzKernel K D B L)
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation (functionKernel K) F r e σ t)
    (hsol : EntropySolution ρ e F f (functionKernel K) σN t) :
    Theorem1 ρ r e F f (functionKernel K) t σ σN c :=
  theorem1_weak_ld hd hN ht hσ hσN hc e hK.velocity hK.mean (hK.div_mem hd) hF hr heq hsol

theorem theorem1_lorentz_functions
    (hd : 1 < d) (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E) (hK : LorentzKernel K D B L)
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : FunctionFluxEquation K F r e σ t)
    (hsol : FunctionEntropySolution ρ w e F f K D σN t) :
    FunctionEstimate ρ r w e F f K D t σ σN c :=
  theorem1_functions hN ht hσ hσN hc e (hK.integrable hd) (hK.mem hd) (hK.div_mem hd)
    hF hr heq hsol

end JabinWang
