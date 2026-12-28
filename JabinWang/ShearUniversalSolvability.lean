import JabinWang.ShearUniversalCost

/-!
# Universal solvability for perturbed shears and arbitrary speeds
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

open EntropyTests

variable {a b : ℝ}

theorem exponential_solvable {P : (State N m → ℝ) → Prop}
    (hN : 0 < N) (hg : Speed g)
    (h : ∀ p, FiniteEntropyDensity (base N m) p → (P p ↔ Admissible p g 1 1)) :
    (∀ p, FiniteEntropyDensity (base N m) p → P p) ↔ ExponentialCost g := by
  rw [exponential_admissible_iff hN hg]
  exact forall_congr' fun p => forall_congr' fun hp => h p hp

theorem exponential_solvable_near {P : (State N m → ℝ) → Prop}
    (hN : 0 < N) (hg : Speed g) (ha : 0 < a) (ha' : a ≤ 1)
    (h : ∀ p, FiniteEntropyDensity (base N m) p → (P p ↔ Admissible p g 1 1)) :
    (∀ p, NearUniform p a → P p) ↔ ExponentialCost g := by
  rw [exponential_test_iff hN hg ha ha']
  exact forall_congr' fun p => forall_congr' fun hp => h p hp.finite

/-- At one fixed positive viscosity and one fixed positive horizon, it
suffices to consider a single particle count. The criterion itself
mentions none of these parameters or the interaction. -/
theorem transverse_universal_iff (hN : 0 < N) (hT : 0 < T) (hθ : 0 < θ) (hle : θ ≤ σ)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) :
    let F := field e g + H
    ((∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
      ∃ ρ w, Theorem1Solution p ρ w e F f κ θ σ T) ↔ ExponentialCost g) ∧
    ((∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
      ∃ ρ, EntropySolution ρ e F f κ σ T ∧ ρ 0 =ᵐ[base N m] p) ↔ ExponentialCost g) ∧
    (SiteBound F g → ((∀ p : State N m → ℝ, FiniteEntropyDensity (base N m) p →
      ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e F κ σ T ∧
        ρ 0 =ᵐ[base N m] p) ↔ ExponentialCost g)) := by
  have hg := h.speed e
  exact ⟨exponential_solvable hN hg (fun _ hp =>
      (transverse_criterion hN hT hθ hle e hk hd hK h hp).1),
    exponential_solvable hN hg (fun _ hp =>
      (transverse_criterion hN hT hθ hle e hk hd hK h hp).2),
    fun hb => exponential_solvable hN hg (fun _ hp =>
      site_probability_iff hN hT (hθ.trans_le hle) e hk hd hK h hb hp)⟩

theorem transverse_near_iff (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ)
    (ha : 0 < a) (ha' : a ≤ 1) (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) :
    let F := field e g + H
    ((∀ p : State N m → ℝ, NearUniform p a →
      ∃ ρ, EntropySolution ρ e F f κ σ T ∧ ρ 0 =ᵐ[base N m] p) ↔ ExponentialCost g) ∧
    (SiteBound F g → ((∀ p : State N m → ℝ, NearUniform p a →
      ∃ ρ, ProbabilityData ρ T ∧ CompactParticleEquation ρ e F κ σ T ∧
        ρ 0 =ᵐ[base N m] p) ↔ ExponentialCost g)) := by
  have hg := h.speed e
  exact ⟨exponential_solvable_near hN hg ha ha' (fun _ hp =>
      (transverse_criterion hN hT hσ le_rfl e hk hd hK h hp).2),
    fun hb => exponential_solvable_near hN hg ha ha' (fun _ hp =>
      site_probability_iff hN hT hσ e hk hd hK h hb hp)⟩

end Shear

end

end JabinWang
