import JabinWang.GreenSingularIntegral
import JabinWang.ShearGreenCriterion

/-!
# An explicit integral test for solvability at a fixed particle count
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

/-- The integral uses the transverse one-label law only. The inner
integral is over cell volume and uses the absolute speed. -/
def interactionCost (p : State N m → ℝ) (g : Cell m → ℝ) (i : Fin N) :=
  ∫⁻ y, ∫⁻ x, ENNReal.ofReal ‖g x‖ * singular x y ∂torusVolume m ∂site i p

theorem finiteCost_iff (hm : 1 < m) (hp : FiniteEntropyDensity (base N m) p)
    (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    FiniteCost p g ↔ ∀ i, interactionCost p g i < ⊤ := by
  rw [← admissible_cost_iff hm hp hg hi,admissible_energy_iff hm hp hg hi]
  apply forall_congr'
  intro i
  rw [energy_formula hm hg hi]
  rfl

theorem pair_criterion (hm : 1 < m) (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hp : FiniteEntropyDensity (base N m) p) :
    let F := field e g + H
    ((∃ ρ w, Theorem1Solution p ρ w e F f κ θ σ T) ↔ ∀ i, interactionCost p g i < ⊤) ∧
    ((∃ ρ, EntropySolution ρ e F f κ σ T ∧ ρ 0 =ᵐ[base N m] p) ↔
      ∀ i, interactionCost p g i < ⊤) ∧
    (SiteBound F g → ((∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e F κ σ T ∧
      ρ 0 =ᵐ[base N m] p) ↔ ∀ i, interactionCost p g i < ⊤)) := by
  have hi := finiteCost_iff hm hp h.measurable (h.speed e).integrable
  obtain ⟨h₁,h₂,h₃⟩ := cost_criterion hm hN hT hθ hle e hk hd hK h hp
  exact ⟨h₁.trans hi,h₂.trans hi,fun hb => (h₃ hb).trans hi⟩

end Shear

end

end JabinWang
