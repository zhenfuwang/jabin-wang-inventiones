import JabinWang.Theorem1W1ProductLaw
import JabinWang.InitialRelative
import JabinWang.InitialInequality

/-!
# The first-order entropy estimates from prescribed initial densities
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

open Inviscid

/-- Every solution and gradient chosen by Proposition 1 work for every
first-order comparison. The particle law itself is its selected trace. -/
theorem InitialLaws.w1_family (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (h : InitialLaws p ρ w e F f κ T ν) :
    ∃ v, InitialFamily p ρ r v e F f κ T σ c ν (fun q => W1Reference q T c B (d*C)) := by
  obtain ⟨v,hv⟩ := theorem1_w1_uniform h.time hc e hk hd hF hr heq
  refine ⟨v, ⟨hv.toReferenceVersion, h.time, hσ, hv.regularity, hv.equation, ?_⟩,
    fun N hn => ⟨w N, h.particle N hn⟩, h.finite⟩
  intro N hn
  have hw := h.particle N hn
  have hi := (hv.initial_kl h.time.le hn hw.toProbabilityData).1.mpr
    ((densityKL_congr hw.initial_law (ae_eq_refl _)).trans_ne (h.finite N hn))
  exact hw.w1_law hn (h.positive N hn) h.time hσ hc e hk hd hF hr heq hv.toReferenceVersion hi

/-- Construct the particle laws and all estimates directly from
prescribed initial densities with finite relative entropy. -/
theorem theorem1_w1_from_initial_of_multiplier (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hν : ∀ N, 0 < N → 0 < ν N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → particleKL (torusVolume d) (p N) (r 0) ≠ ∞) :
    ∃ ρ w v, InitialLaws p ρ w e F f κ T ν ∧
      InitialFamily p ρ r v e F f κ T σ c ν (fun q => W1Reference q T c B (d*C)) := by
  obtain ⟨_, hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  obtain ⟨ρ, w, h⟩ := proposition1_family_of_multiplier hT e hk hd hF hb hν hn hm fun N hi =>
    (hv.finite_iff hT.le hi (hn N hi) (hm N hi)).mp (h₀ N hi)
  obtain ⟨v, hv'⟩ := h.w1_family hσ hc e hk hd hF hr heq
  exact ⟨ρ, w, v, h, hv'⟩

theorem theorem1_w1_from_initial (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hν : ∀ N, 0 < N → 0 < ν N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → particleKL (torusVolume d) (p N) (r 0) ≠ ∞) :
    ∃ ρ w v, InitialLaws p ρ w e F f κ T ν ∧
      InitialFamily p ρ r v e F f κ T σ c ν (fun q => W1Reference q T c B (d*C)) :=
  theorem1_w1_from_initial_of_multiplier hT hσ hc e hk hd hF
    (FieldMultiplier.of_top e hb) hr heq hν hn hm h₀

end JabinWang
