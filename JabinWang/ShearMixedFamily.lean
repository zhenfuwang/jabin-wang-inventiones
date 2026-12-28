import JabinWang.ShearMixedCriterion
import JabinWang.CriticalChaos

/-!
# A common particle family for transverse motion and Corollary 1
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m : ℕ} {T σ c A B : ℝ} {g : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : ∀ N, State N m → ℝ} {ρ : ∀ N, ℝ → State N m → ℝ} {w : ∀ N, Fin N → Slab N m → E}
  {r : ℝ → Cell (m+1) → ℝ} {P : Set ℝ} {τ : ℕ → ℝ}

/-- The initial criterion chooses a whole family before any
reference solution, viscosity limit or sequence of marginal orders. -/
theorem transverse_family_iff (hT : 0 < T) (hτ : ∀ N, 0 < N → 0 < τ N)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A)
    (hp : ∀ N, 0 < N → FiniteEntropyDensity (base N m) (p N)) :
    (∃ ρ w, CriticalLaws p ρ w e (field e g + H) f κ T τ) ↔
      ∀ N, 0 < N → Admissible (p N) g 1 1 := by
  constructor
  · rintro ⟨ρ,w,hρ⟩ N hN
    exact (transverse_criterion hN hT (hτ N hN) le_rfl e hk hd hK h (hp N hN)).1.mp
      ⟨ρ N,w N,hρ.theorem1 e hk hd h.divergence N hN⟩
  intro hi
  choose! ρ w hw using fun N hN =>
    transverse_existence hN hT (hτ N hN) le_rfl e hk hd hK h (hp N hN) (hi N hN)
  have h₀ (N) (hN : 0 < N) :=
    (absoluteKL_formula (hp N hN).nonneg (hp N hN).mass).1.mpr (hp N hN).finite
  exact ⟨ρ,w,⟨hT,hτ,fun N hN => (hw N hN).1.toProposition1Solution,h₀⟩,
    fun N hN => (hw N hN).1.current,fun N hN => (hw N hN).2⟩

theorem corollary1_transverse (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin (m+1)) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hK : TransverseKernel κ K B)
    (h : Perturbation g H e f A) (hr : TorusReference r T c P) (hex : referenceExponent (m+1) ∈ P)
    (heq : CompactFluxEquation κ (field e g + H) r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hp : ∀ N, 0 < N → FiniteEntropyDensity (base N m) (p N))
    (ha : ∀ N, 0 < N → Admissible (p N) g 1 1)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (hi : Tendsto (fun N => particleKL (torusVolume (m+1)) (p N) (r 0)) atTop (𝓝 0)) :
    let F := field e g + H
    ∃ ρ w v, CriticalLaws p ρ w e F f κ T τ ∧
      InitialFamily p ρ r v e F f κ T σ c τ (fun a => TorusReference a T c P) ∧
      Tendsto (fun N => intervalKL (ρ N) v T) atTop (𝓝 0) ∧
      ((∀ᶠ N in atTop, ExchangeableDensity (torusVolume (m+1)) (p N)) →
        (∀ k, 0 < k → Tendsto (fun N => intervalMarginalError k (ρ N) v T) atTop (𝓝 0)) ∧
        ∀ l : ℕ → ℕ, (∀ᶠ N in atTop, 0 < l N) →
          Tendsto (fun N => (l N : ℝ) / N) atTop (𝓝 0) →
          Tendsto (fun N => l N * (particleKL (torusVolume (m+1)) (p N) (r 0)).toReal)
            atTop (𝓝 0) →
          Tendsto (fun N => l N * (σ - τ N) ^ 2) atTop (𝓝 0) →
          Tendsto (fun N => intervalMarginalError (l N) (ρ N) v T) atTop (𝓝 0)) := by
  obtain ⟨ρ,w,hu⟩ := (transverse_family_iff hT hτ e hk hd hK h hp).mpr ha
  obtain ⟨v,hv⟩ := hu.toInitialLaws.compare hσ hc e hk hd h.divergence hr hex heq
  exact ⟨ρ,w,v,hu,hv,hv.entropy_tendsto hlim hi,fun he =>
    ⟨hv.chaos hlim hi he,fun _ => hv.growing hlim he⟩⟩

end Shear

end

end JabinWang
