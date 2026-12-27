import JabinWang.VortexUniformComparison

/-!
# Viscosity-uniform chaos estimates from product initial data for the vortex equation
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology

noncomputable section

variable {N : ℕ} {T t σ τ c B J M Γ A U G : ℝ} {r v : ℝ → Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin 2 → E} {ρ : ℝ → (Fin N → Cell 2) → ℝ}

variable {C δ : ℝ}

export Inviscid (riskConstant riskConstant_nonneg ProductEstimates)

theorem ProductLaw.estimates (h : ProductLaw ρ e (r 0) Γ τ T) (hN : 0 < N)
    (hr : SmoothReference r T c) (hc : 0 < c) (hC : 0 ≤ C)
    (hδ : 1 / (N : ℝ) ≤ δ) (hkl : intervalKL ρ r T ≤ ENNReal.ofReal (C * δ)) :
    ProductEstimates ρ r T C δ :=
  ProductEstimates.of_interval hN h.limit (fun _ ht => h.symmetric ht)
    (fun _ hs x => hc.trans_le (hr.lower _ hs x))
    (fun s _ => (hr.slice s).1.continuous.measurable) hr.mass hC hδ hkl

/-- Both particle construction and error estimates hold without any
lower bound on positive particle viscosities uniform in the particle count. -/
theorem theorem2_product_vorticity (e : OrthonormalBasis (Fin 2) ℝ E)
    (hT : 0 < T) (hσ : 0 ≤ σ) (hc : 0 < c) (hr : SmoothReference r T c)
    (he : Equation4 Γ r σ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ τ : ℝ, 0 < τ →
      (∃ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (r 0) Γ τ T) ∧
      ∀ ρ : ℝ → (Fin N → Cell 2) → ℝ, ProductLaw ρ e (r 0) Γ τ T →
        ProductEstimates ρ r T C (errorScale N σ τ) := by
  obtain ⟨v,c',M,U,G,h⟩ := smooth_comparison e hT hσ hc hr he
  have hA := (biot_velocity Γ).nonneg
  have hc' := uniformConstant_pos h.pos.le hA hT.le
  refine ⟨_,hc',fun N hN τ hτ => ⟨product_law hN hT hτ e Γ h.family.reference,?_⟩⟩
  intro ρ hp
  have hl := (hp.comparison hN hT h.family hr.smooth.continuous.continuousOn).1
  exact hp.estimates hN hr hc hc'.le (le_add_of_nonneg_right (abs_nonneg _))
    (linear_bound hN h.pos.le hA (hp.initial_kl hT.le h.family.reference) hl)

end

end SquareGreen

end JabinWang
