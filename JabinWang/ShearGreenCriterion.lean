import JabinWang.ShearInitialCost
import JabinWang.ShearSiteCriterion
import JabinWang.ShearMixedFamily

/-!
# A static Green criterion for the particle equation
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

/-- The heat test can be replaced throughout by the integral of a
single time-independent cost. -/
theorem cost_criterion (hm : 1 < m) (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hp : FiniteEntropyDensity (base N m) p) :
    let F := field e g + H
    ((∃ ρ w, Theorem1Solution p ρ w e F f κ θ σ T) ↔ FiniteCost p g) ∧
    ((∃ ρ, EntropySolution ρ e F f κ σ T ∧ ρ 0 =ᵐ[base N m] p) ↔ FiniteCost p g) ∧
    (SiteBound F g → ((∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e F κ σ T ∧
      ρ 0 =ᵐ[base N m] p) ↔ FiniteCost p g)) := by
  have hi := admissible_cost_iff hm hp h.measurable (h.speed e).integrable
  obtain ⟨h₁,h₂⟩ := transverse_criterion hN hT hθ hle e hk hd hK h hp
  exact ⟨h₁.trans hi,h₂.trans hi,fun hb =>
    (site_probability_iff hN hT (hθ.trans_le hle) e hk hd hK h hb hp).trans hi⟩

theorem cost_existence (hm : 1 < m) (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hp : FiniteEntropyDensity (base N m) p)
    (hi : FiniteCost p g) :
    ∃ ρ w, Theorem1Solution p ρ w e (field e g + H) f κ θ σ T ∧
      ShiftedControl p ρ T (currentCoefficient N κ f σ T) :=
  transverse_existence hN hT hθ hle e hk hd hK h hp
    ((admissible_cost_iff hm hp h.measurable (h.speed e).integrable).mpr hi)

theorem power_cost_iff {a : ℝ} (hN : 0 < N) (hp : FiniteEntropyDensity (base N m) p)
    (hg : Speed g) (hu : Controlled g a) (hl : Dominates g a)
    (ha : 2 < a) (hm : a < m) :
    FiniteCost p g ↔ InitialMoment p (a-2) := by
  have hm' : 1 < m := by exact_mod_cast (show (1:ℝ) < m by linarith)
  exact (admissible_cost_iff hm' hp hg.measurable hg.integrable).symm.trans
    (admissible_moment_iff hN hp hg hu hl ha hm)

end Shear

end

end JabinWang
