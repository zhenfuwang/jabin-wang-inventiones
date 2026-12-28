import JabinWang.Proposition1
import JabinWang.StrongChaos

/-!
# Particle laws for a family of prescribed initial densities
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T t σ τ c b : ℝ} {r u s v : ℝ → Cell d → ℝ} {κ : KernelDistribution d}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {P Q : Set ℝ}
  {ρ q : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ} {ν : ℕ → ℝ}
  {B C θ H S : ℝ} {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E}
  {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ} {m : ℕ → ℕ} {j : ℕ}

/-- All laws and weak gradients are fixed before choosing a comparison
density, a reference diffusivity or a marginal order. -/
structure InitialLaws (p : ∀ N : ℕ, (Fin N → Cell d) → ℝ)
    (ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ)
    (w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (T : ℝ) (ν : ℕ → ℝ) : Prop where
  time : 0 < T
  positive : ∀ N, 0 < N → 0 < ν N
  particle : ∀ N, 0 < N → Proposition1Solution (p N) (ρ N) (w N) e F f κ (ν N) (ν N) T
  finite : ∀ N, 0 < N → absoluteKL (Measure.pi fun _ => torusVolume d) (p N) ≠ ∞

theorem proposition1_family_of_multiplier (hT : 0 < T) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hν : ∀ N, 0 < N → 0 < ν N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → absoluteKL (Measure.pi fun _ => torusVolume d) (p N) ≠ ∞) :
    ∃ ρ w, InitialLaws p ρ w e F f κ T ν := by
  have hex (N) (hN : 0 < N) :=
    proposition1_of_multiplier hN hT (hν N hN) le_rfl e hk hd hF hb (hn N hN) (hm N hN) (h₀ N hN)
  choose! ρ w hw using hex
  exact ⟨ρ, w, hT, hν, hw, h₀⟩

theorem proposition1_family (hT : 0 < T) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hν : ∀ N, 0 < N → 0 < ν N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → absoluteKL (Measure.pi fun _ => torusVolume d) (p N) ≠ ∞) :
    ∃ ρ w, InitialLaws p ρ w e F f κ T ν :=
  proposition1_family_of_multiplier hT e hk hd hF (FieldMultiplier.of_top e hb) hν hn hm h₀

namespace InitialLaws

variable (h : InitialLaws p ρ w e F f κ T ν)
include h

theorem entropy : ∀ N, 0 < N → CompactEntropySolution (ρ N) (w N) e F f κ (ν N) T :=
  fun N hn => (h.particle N hn).toCompactEntropySolution

theorem initialKL (hN : 0 < N) :
    particleKL (torusVolume d) (ρ N 0) (r 0) = particleKL (torusVolume d) (p N) (r 0) :=
  particleKL_congr (h.particle N hN).initial_law (ae_eq_refl _)

theorem symmetric (he : ∀ᶠ N in atTop, ExchangeableDensity (torusVolume d) (p N)) :
    ∀ᶠ N in atTop, ExchangeableOn (ρ N) T := by
  filter_upwards [eventually_gt_atTop 0, he] with N hn hN
  exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => (h.particle N hn).symmetric hN t ht

end InitialLaws

end JabinWang
