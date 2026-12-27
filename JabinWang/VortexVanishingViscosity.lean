import JabinWang.VortexProductEstimates

/-!
# Simultaneous propagation of chaos and vanishing viscosity for a smooth vortex equation
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology

noncomputable section

variable {N : ℕ} {T t σ τ c B J M Γ A U G : ℝ} {r v : ℝ → Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin 2 → E} {ρ : ℝ → (Fin N → Cell 2) → ℝ}

variable {p : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ} {C : ℝ}
    {ν : ℕ → ℝ}

export Inviscid (product_limits errorScale_tendsto)

/-- Choose the initial product laws and solve the interacting equations.
The limit viscosity may vanish. There is no restriction on how quickly the
positive viscosities approach it. -/
theorem vortex_limit (e : OrthonormalBasis (Fin 2) ℝ E) (hT : 0 < T) (hσ : 0 ≤ σ)
    (hc : 0 < c) (hr : SmoothReference r T c) (he : Equation4 Γ r σ T)
    (hpos : ∀ N, 0 < N → 0 < ν N) (hν : Tendsto ν atTop (𝓝 σ)) :
    ∃ (C : ℝ) (p : ∀ N : ℕ, ℝ → (Fin N → Cell 2) → ℝ),
      0 < C ∧ (∀ N, 0 < N → ProductLaw (p N) e (r 0) Γ (ν N) T ∧
        ProductEstimates (p N) r T C (errorScale N σ (ν N))) ∧
      Tendsto (fun N => intervalKL (p N) r T) atTop (𝓝 0) ∧
      Tendsto (fun N => intervalEmpiricalRisk (p N) r T) atTop (𝓝 0) ∧
      ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
        Tendsto (fun N => (m N : ℝ) * errorScale N σ (ν N)) atTop (𝓝 0) →
        Tendsto (fun N => intervalMarginalError (m N) (p N) r T) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := theorem2_product_vorticity e hT hσ hc hr he
  have hx (N : ℕ) : ∃ ρ : ℝ → (Fin N → Cell 2) → ℝ,
      0 < N → ProductLaw ρ e (r 0) Γ (ν N) T ∧
        ProductEstimates ρ r T C (errorScale N σ (ν N)) := by
    by_cases hN : 0 < N
    · obtain ⟨⟨ρ,hρ⟩,hb⟩ := h N hN _ (hpos N hN)
      exact ⟨ρ, fun _ => ⟨hρ,hb ρ hρ⟩⟩
    exact ⟨0,fun hn => (hN hn).elim⟩
  choose p hp using hx
  exact ⟨C,p,hC,hp, product_limits (fun N hn => (hp N hn).2) (errorScale_tendsto hν)⟩

end

end SquareGreen

end JabinWang
