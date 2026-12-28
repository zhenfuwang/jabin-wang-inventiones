import JabinWang.ShearEquivalence
import JabinWang.Theorem1W1Initial
import JabinWang.InitialChaos

/-!
# A common family of particle laws for all comparison solutions
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

variable {m N : ℕ} {T σ c B C : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ} {κ : KernelDistribution (m+1)}
  {p : ∀ N, State N m → ℝ} {ρ : ∀ N, ℝ → State N m → ℝ}
  {w : ∀ N, Fin N → Slab N m → E}
  {r v : ℝ → Cell (m+1) → ℝ} {τ : ℕ → ℝ}

/-- The particle laws and gradients are fixed without specifying a
reference density, limiting viscosity or marginal order. -/
structure Family (p : ∀ N, State N m → ℝ) (ρ : ∀ N, ℝ → State N m → ℝ)
    (w : ∀ N, Fin N → Slab N m → E) (e : Fin (m+1) → E)
    (g : Cell m → ℝ) (κ : KernelDistribution (m+1)) (T : ℝ) (τ : ℕ → ℝ) : Prop where
  time : 0 < T
  positive : ∀ N, 0 < N → 0 < τ N
  finite : ∀ N, 0 < N → FiniteEntropyDensity (base N m) (p N)
  particle : ∀ N, 0 < N → Solution (p N) (ρ N) (w N) e g κ (τ N) (τ N) T

theorem family_iff (hT : 0 < T) (hτ : ∀ N, 0 < N → 0 < τ N)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (ha : Parallel κ)
    (hF : BoundedDivergence (field e g) 0 e)
    (hp : ∀ N, 0 < N → FiniteEntropyDensity (base N m) (p N)) :
    (∃ ρ w, Family p ρ w e g κ T τ) ↔ ∀ N, 0 < N → Admissible (p N) g 1 1 := by
  have he := fun N hN => (criterion hN hT (hτ N hN) le_rfl e hk hd ha hF (hp N hN)).1
  refine ⟨fun ⟨ρ,w,h⟩ N hN => (he N hN).mp ⟨ρ N,w N,h.particle N hN⟩,fun hi => ?_⟩
  choose! ρ w hw using fun N hN => (he N hN).mpr (hi N hN)
  exact ⟨ρ,w,hT,hτ,hp,hw⟩

namespace Family

theorem laws (h : Family p ρ w e g κ T τ) : InitialLaws p ρ w e (field e g) 0 κ T τ :=
  ⟨h.time,h.positive,fun N hN => (h.particle N hN).toProposition1Solution,
    fun N hN => (absoluteKL_formula (h.finite N hN).nonneg (h.finite N hN).mass).1.mpr
      (h.finite N hN).finite⟩

variable {e₀ : OrthonormalBasis (Fin (m+1)) ℝ E} (h : Family p ρ w e₀ g κ T τ)
include h

theorem compare (hσ : 0 < σ) (hc : 0 < c) (hk : NegSobolev κ)
    (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ (field e₀ g) r e₀ σ T) :
    ∃ v, InitialFamily p ρ r v e₀ (field e₀ g) 0 κ T σ c τ := by
  obtain ⟨v,hv⟩ := theorem1_quadratic_uniform h.time hc e₀ hk hd hF hr
    (referenceExponent_mem _) heq
  refine ⟨v,⟨hv.toReferenceVersion,h.time,hσ,hv.regularity,hv.equation,?_⟩,
    fun N hN => ⟨w N,h.laws.particle N hN⟩,h.laws.finite⟩
  intro N hN
  exact (h.laws.particle N hN).selected hN h.time (h.positive N hN) hσ hc e₀ hk hd hF hr
    (referenceExponent_mem _) heq hv

theorem first_order (hσ : 0 < σ) (hc : 0 < c) (hk : NegSobolev κ)
    (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence (field e₀ g) 0 e₀)
    (hr : Inviscid.W1Reference r T c B C) (heq : CompactFluxEquation κ (field e₀ g) r e₀ σ T) :
    ∃ v, InitialFamily p ρ r v e₀ (field e₀ g) 0 κ T σ c τ
      (fun q => Inviscid.W1Reference q T c B ((m+1 : ℕ)*C)) :=
  h.laws.w1_family hσ hc e₀ hk hd hF hr heq

end Family

end

end Shear

end JabinWang
