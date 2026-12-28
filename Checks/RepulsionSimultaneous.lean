import Checks.RepulsionTransverse

/-!
# Sharp estimates simultaneous in the external field and the interaction
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

/-- Estimates on the law alone. The entropy in the first bound is
normalized by N. The marginal entropy is not divided by k. -/
structure SharpEvolution (ρ : ℝ → (Fin N → Cell d) → ℝ) (σ T : ℝ) : Prop where
  initial : ρ 0 =ᵐ[base N d] productDensity N (fun _ => 1)
  initial_entropy : particleKL (torusVolume d) (ρ 0) (fun _ => 1) = 0
  exchangeable : ∀ t ∈ Icc 0 T, ExchangeableDensity (torusVolume d) (ρ t)
  singleton : ∀ t ∈ Icc 0 T, ∀ a : Fin 1 ↪ Fin N,
    marginalDensity (torusVolume d) a (ρ t) =ᵐ[base 1 d] fun _ => 1
  particle : 1 < N → ∀ t ∈ Icc 0 T,
    let H := particleKL (torusVolume d) (ρ t) (fun _ => 1)
    ENNReal.ofReal (lowerRate σ * (min t 1)^2 / N) ≤ H ∧
      H ≤ ENNReal.ofReal (upperRate σ * (min t 1)^2 / N)
  marginal : 1 < N → ∀ t ∈ Icc 0 T, ∀ k, 0 < k → ∀ b : Fin k ↪ Fin N,
    let q := marginalDensity (torusVolume d) b (ρ t)
    let l := eLpNorm (q - productDensity k (fun _ => 1)) 1 (base k d)
    let D := ∫ x, (q x - 1)^2 ∂base k d
    let H := absoluteKL (base k d) q
    let a := scale N k t
    ENNReal.ofReal (linearLower σ T * a) ≤ l ∧ l ≤ ENNReal.ofReal (linearUpper T * a) ∧
    ENNReal.ofReal (lowerRate σ * a^2) ≤ H ∧ H ≤ ENNReal.ofReal D ∧ D ≤ (linearUpper T * a)^2
  interval : 1 < N → ∀ k, 0 < k → k ≤ N →
    let D := intervalMarginalError k ρ (fun _ _ => 1) T
    D = essentialMarginalError k ρ (fun _ _ => 1) T ∧
    ENNReal.ofReal (linearLower σ T * scale N k T) ≤ D ∧
    D ≤ ENNReal.ofReal (linearUpper T * scale N k T)

theorem sharp_evolution {j : Fin d} {e : Fin d → E}
    (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (he : Orthonormal ℝ e)
    (hp : Proposition1Solution (fun _ => 1) ρ w e 0 0 (interaction j) σ σ T) :
    SharpEvolution ρ σ T := by
  obtain ⟨hi,h₀⟩ := initial_product hp
  refine ⟨hi,h₀,hp.symmetric (fun _ => ae_eq_refl _),
    fun _ ht => uniform_labels he hσ hp hN hT ht,
    fun hn _ ht => entropy hn hσ he hp ht, fun hn _ ht _ hk b => ?_,
    fun hn _ hk hle => linear_interval he hσ hp hT hn hk hle⟩
  obtain ⟨hl,hu⟩ := linear he hσ hp hT hn ht hk b
  exact ⟨hl,hu,marginal_entropy he hσ hp hT hn ht hk b⟩

/-- The particle laws and all the rate constants can be chosen before
specifying any of the transverse solenoidal perturbations. -/
theorem simultaneous (j : Fin d) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E) :
    ∃ (P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
      (W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E),
      ∀ N, 0 < N →
        SharpEvolution (P N) σ T ∧
        Proposition1Solution (fun _ => 1) (P N) (W N) e 0 0 (interaction j) σ σ T ∧
        ∀ F τ, Transverse j e F τ →
          Proposition1Solution (fun _ => 1) (P N) (W N) e F 0 (interaction j + τ) σ σ T ∧
          Theorem1 (P N) (fun _ _ => 1) e F 0 (interaction j + τ) T σ σ 1 := by
  choose! P W hp using fun (N : ℕ) (hn : 0 < N) => existence j hT hσ e hn
  exact ⟨P,W,fun N hn => ⟨sharp_evolution hn hT hσ e.orthonormal (hp N hn),hp N hn,
    fun _ _ h => h.solution e hn hT hσ (hp N hn)⟩⟩

end Checks.Repulsion

end JabinWang
