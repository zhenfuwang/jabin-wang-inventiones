import JabinWang.CollisionKernel
import JabinWang.GradientKernel
import JabinWang.Theorem1Compact

/-!
# Theorem 1 for three classes of interactions in Section 1.3

The kernel and its divergence are discharged from the structural
hypotheses of each application. The field, reference equation and
particle equation are exactly those of the compact formulation.
-/

namespace JabinWang
open MeasureTheory
open scoped ENNReal NNReal

variable {N d n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {t σ σN c : ℝ}

theorem theorem1_hamiltonian
    {ρ : ℝ → (Fin N → Cell (n + n)) → ℝ} {r : ℝ → Cell (n + n) → ℝ}
    {F : Cell (n + n) → E} {f H : Cell (n + n) → ℝ}
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin (n + n)) ℝ E)
    (hH : MemLp H ∞ (torusVolume (n + n)))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation (hamiltonianKernel H) F r e σ t)
    (hsol : EntropySolution ρ e F f (hamiltonianKernel H) σN t) :
    Theorem1 ρ r e F f (hamiltonianKernel H) t σ σN c :=
  theorem1_compact hN ht hσ hσN hc e ⟨_, hamiltonian_size hH⟩
    (hamiltonian_divergence H).div_mem hF hr heq hsol

theorem theorem1_collision {M : Fin d → Fin d → Cell d → ℝ} {u : Cell d → ℝ}
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hu : Integrable u (torusVolume d)) (hm : ∀ i j, Continuous (M i j)) (ha : SkewOnCell M)
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation (collisionKernel M u) F r e σ t)
    (hsol : EntropySolution ρ e F f (collisionKernel M u) σN t) :
    Theorem1 ρ r e F f (collisionKernel M u) t σ σN c :=
  theorem1_compact hN ht hσ hσN hc e (collision_mem hu hm) (collision_divergence ha u).div_mem
    hF hr heq hsol

theorem theorem1_gradient {ψ : Cell d → ℝ} {C : ℝ≥0}
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hψ : LipschitzWith C ψ) (hp : ∀ b : Fin d → ℤ, Function.Periodic ψ (fun j => (b j : ℝ)))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation (gradientKernel ψ) F r e σ t)
    (hsol : EntropySolution ρ e F f (gradientKernel ψ) σN t) :
    Theorem1 ρ r e F f (gradientKernel ψ) t σ σN c :=
  theorem1_compact hN ht hσ hσN hc e ⟨_, gradient_lipschitz_size hψ hp⟩
    ⟨_, gradient_div_size hψ hp⟩ hF hr heq hsol

end JabinWang
