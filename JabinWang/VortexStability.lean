import JabinWang.Theorem2Stability
import JabinWang.VortexUniformComparison

/-!
# Entropy stability for smooth positive periodic vorticities at arbitrary viscosity
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology

noncomputable section

variable {N : ℕ} {T t σ τ c B J M Γ A U G : ℝ} {r v : ℝ → Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin 2 → E} {ρ : ℝ → (Fin N → Cell 2) → ℝ}


variable {s : ℝ → Cell 2 → ℝ} {b : ℝ}

/-- The linear and quadratic costs use constants fixed by the second
solution. The first can be any smooth positive solution of unit mass. -/
theorem Equation4.stability (hs : SmoothReference s T b) (hb : 0 < b)
    (hse : Equation4 Γ s σ T) (hT : 0 < T) (hσ : 0 ≤ σ) :
    ∃ M U G, 0 < M ∧ ∀ {r : ℝ → Cell 2 → ℝ} {c τ : ℝ},
      0 ≤ τ → 0 < c → SmoothReference r T c → Equation4 Γ r τ T →
      Stability r s M U G (|Γ| * distanceBound) σ τ T := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨v,b',M,U,G,hv⟩ := smooth_comparison e hT hσ hb hs hse
  refine ⟨M,U,G,hv.pos,?_⟩
  intro r c τ hτ hc hr he
  obtain ⟨u,c',M',U',G',hu⟩ := smooth_comparison e hT hτ hc hr he
  have h := hu.family.stability e hv.family (by decide) hT hτ (no_external_field e)
    MemLp.zero (biot_essential Γ)
  rw [add_zero] at h
  exact h.continuous hu.family.reference hv.family.reference hT
    hr.smooth.continuous.continuousOn hs.smooth.continuous.continuousOn

/-- Viscous and inviscid uniqueness on the closed time interval. -/
theorem Equation4.unique (hr : SmoothReference r T c) (hs : SmoothReference s T b)
    (hc : 0 < c) (hb : 0 < b) (he : Equation4 Γ r σ T) (hse : Equation4 Γ s σ T)
    (hT : 0 < T) (hσ : 0 ≤ σ) (h0 : r 0 =ᵐ[torusVolume 2] s 0) : EqOn r s (Icc 0 T) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨u,c',M,U,G,hu⟩ := smooth_comparison e hT hσ hc hr he
  obtain ⟨v,b',M',U',G',hv⟩ := smooth_comparison e hT hσ hb hs hse
  have h := hu.family.stability e hv.family (by decide) hT hσ (no_external_field e)
    MemLp.zero (biot_essential Γ)
  exact (h.uniqueness hu.family.reference hv.family.reference hT h0).2
    hr.smooth.continuous.continuousOn hs.smooth.continuous.continuousOn

end

end SquareGreen

end JabinWang
