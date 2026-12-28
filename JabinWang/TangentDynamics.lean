import JabinWang.TangentRows
import JabinWang.Proposition1

/-!
# Transferring a weak particle equation across tangential drifts
-/

namespace JabinWang

open MeasureTheory Set Existence Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {N d : ℕ} {κ τ : KernelDistribution d} {ρ : ℝ → Config N d → ℝ}
  {p : Config N d → ℝ} {T s σ : ℝ} {φ : SpaceTime N d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {w : Fin N → SpaceTime N d → E}

variable {G : Cell d → E} {θ : ℝ}

/-- An additional velocity gives a finite, vanishing action on all
moving tests. No square integrability under the particle law is imposed. -/
def NullCurrent (ρ : ℝ → Config N d → ℝ) (e : Fin d → E) (G : Cell d → E) (s : ℝ) : Prop :=
  let μ := particleLaw (base N d) ρ s
  ∀ φ, MovingConfiguration φ →
    let J := fun z => ∑ i, ⟪G (z.2 i), (movingTest e φ).grad i z⟫
    Integrable J μ ∧ (∫ z, J z ∂μ) = 0

theorem NullCurrent.zero (ρ : ℝ → Config N d → ℝ) (e : Fin d → E) (s : ℝ) :
    NullCurrent ρ e 0 s := by
  simp [NullCurrent]

theorem NullCurrent.regular (h : NullCurrent ρ e G s) (hg : MovingConfiguration φ)
    (hi : Integrable (regularParticleTest e F σ φ) (particleLaw (base N d) ρ s)) :
    let μ := particleLaw (base N d) ρ s
    Integrable (regularParticleTest e (F+G) σ φ) μ ∧
    (∫ z, regularParticleTest e (F+G) σ φ z ∂μ) = ∫ z, regularParticleTest e F σ φ z ∂μ := by
  intro μ
  let J := fun z : SpaceTime N d => ∑ i, ⟪G (z.2 i), (movingTest e φ).grad i z⟫
  have he : regularParticleTest e (F+G) σ φ = fun z => regularParticleTest e F σ φ z + J z := by
    funext z
    simp only [regularParticleTest, J, Pi.add_apply, inner_add_left, Finset.sum_add_distrib,
      add_assoc]
  obtain ⟨hj, hz⟩ := h φ hg
  rw [he, integral_add hi hj, hz, add_zero]
  exact ⟨hi.add hj,rfl⟩

/-- Transfer the equation including its endpoint term. The extra
distribution may have no locally integrable representative. -/
theorem ParticleEquationAt.add_tangent (h : ParticleEquationAt ρ ρ e F κ σ s)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ t x, 0 ≤ ρ t x) (hs : 0 ≤ s)
    (hmass : ∀ t ∈ Icc 0 s, (∫ x, ρ t x ∂base N d) = 1)
    (ha : ∀ᵐ t ∂volume.restrict (Icc 0 s), TangentToLaw τ (ρ t))
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (ht : NegSobolev τ) (hu : DivergenceFreeKernel τ) (he : Orthonormal ℝ e)
    (hG : NullCurrent ρ e G s)
    (hl : ∀ φ, MovingConfiguration φ →
      PairLimits (particleLaw (base N d) ρ s) (κ+τ) e (movingTest e φ)) :
    ParticleEquationAt ρ ρ e (F+G) (κ+τ) σ s := by
  haveI := particleLaw_finite hm hp hmass
  intro φ hg
  obtain ⟨h₁,hi,heq⟩ := h φ hg
  have h₂ := hl φ hg
  obtain ⟨hj,hj'⟩ := hG.regular hg hi
  have hv := tangent_interaction hm hp hs (τ := τ) (by
    filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t hat ht'
    exact ⟨integrable_of_integral_eq_one (hmass t ht'),hat⟩) hk hd ht hu he hg h₁ h₂
  exact ⟨h₂,hj,by rw [hj',hv]; exact heq⟩

theorem ParticleEquationAt.compact (h : ParticleEquationAt ρ ρ e F κ σ s) :
    CompactParticleEquation ρ e F κ σ s := by
  intro φ hg hc
  obtain ⟨_, hi, he⟩ := h φ hg
  exact ⟨hi, by simpa only [hc.terminal,mul_zero,integral_zero] using he⟩

end JabinWang
