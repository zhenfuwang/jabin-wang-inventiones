import Checks.RepulsionChaos

/-!
# Sharpness of growing marginal convergence with matched product data
-/

namespace JabinWang
namespace Checks.Repulsion

open MeasureTheory Set Finset Real RepulsivePotential
open scoped ENNReal RealInnerProductSpace ContDiff

variable {N d : ℕ} {σ T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

variable {p : (Fin N → Cell d) → ℝ} {k : ℕ} {j : Fin d} {e : Fin d → E}

open Filter
open scoped Topology

variable {m : ℕ → ℕ} {t u : ℕ → ℝ}
  {P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}
  {W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}

/-- The particle system is fixed before the observation times and
orders are chosen. The initial law equals the reference product, the
external field is zero and the two diffusivities agree exactly. -/
theorem product_order (j : Fin d) (hT : 0 < T) (hσ : 0 < σ)
    (e : OrthonormalBasis (Fin d) ℝ E) :
    let r := fun (_ : ℝ) (_ : Cell d) => (1 : ℝ)
    ∃ (P : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
      (W : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E),
      (∀ N, 0 < N →
        Proposition1Solution (fun _ => 1) (P N) (W N) e 0 0 (interaction j) σ σ T ∧
        Theorem1 (P N) r e 0 0 (interaction j) T σ σ 1 ∧
        P N 0 =ᵐ[base N d] productDensity N (r 0) ∧
        particleKL (torusVolume d) (P N 0) (r 0) = 0 ∧
        ∀ s ∈ Icc 0 T, ExchangeableDensity (torusVolume d) (P N s)) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N ∧ m N ≤ N) →
        let R := fun N => (m N:ℝ) / N
        (∀ s ∈ Ioc 0 T, Tendsto (fun N =>
          marginalError (torusVolume d) (m N) (P N s) (r s)) atTop (𝓝 0) ↔
          Tendsto R atTop (𝓝 0)) ∧
        (Tendsto (fun N => intervalMarginalError (m N) (P N) r T) atTop (𝓝 0) ↔
          Tendsto R atTop (𝓝 0)) ∧
        (Tendsto (fun N => essentialMarginalError (m N) (P N) r T) atTop (𝓝 0) ↔
          Tendsto R atTop (𝓝 0)) := by
  intro r
  obtain ⟨P,W,h⟩ := (sharp_family j hT hσ e).2
  have hp (N) (hn : 0 < N) := (h N hn).1
  refine ⟨P,W,fun N hn => ?_,fun m hm => ?_⟩
  · obtain ⟨hp',ht,hi,h₀,hx⟩ := h N hn
    exact ⟨hp',ht,hi,h₀,fun s hs => (hx s hs).1⟩
  · exact ⟨fun s hs => (order_iff e.orthonormal hσ hp hs hm).1,
      (order_iff e.orthonormal hσ hp (Set.right_mem_Ioc.mpr hT) hm).2⟩

end Checks.Repulsion

end JabinWang
