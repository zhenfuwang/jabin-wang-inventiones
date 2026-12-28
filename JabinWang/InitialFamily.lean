import JabinWang.Theorem1Existence
import JabinWang.InitialLaws
import JabinWang.SelfTraces
import JabinWang.SelectedFamily

/-!
# One solution family for the initial data and all marginal estimates
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}

/-- A law from Proposition 1 already realizes all the traces used in both
entropy estimates. In particular it keeps the same gradient witness. -/
theorem Proposition1Solution.selected {P : Set ℝ} {ρ : ℝ → (Fin N → Cell d) → ℝ}
    {w : Fin N → ℝ × (Fin N → Cell d) → E} {a : (Fin N → Cell d) → ℝ}
    (hN : 0 < N) (hT : 0 < T) (hσN : 0 < σN) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r T c P) (hp : referenceExponent d ∈ P)
    (heq : CompactFluxEquation κ F r e σ T) (hv : QuadraticTheorem1 r v e F f κ T σ c P)
    (h : Proposition1Solution a ρ w e F f κ θ σN T) :
    SelectedLaw ρ ρ r v e F f κ T σ σN c := by
  obtain ⟨_,ht⟩ := h.traces
  have hs : EntropySolution ρ e F f κ σN T := ⟨w,h.toCompactEntropySolution⟩
  have hu := ht.reference_estimates hN hT hσN hσ hc e hk hd hF hs hr hp heq hv.toReferenceVersion
  obtain ⟨_,_,_,_,_,_,htr⟩ := hv.estimate hN hσN hs
  exact ⟨⟨h.measurable,h.measurable,ae_eq_refl _,ae_of_all _ fun _ => ae_eq_refl _⟩,
    ⟨w,h.toCompactEntropySolution,h.toClosedEntropySolution⟩, hu.quadratic, hu.original,
    fun hi => (htr hi).self_of_jointLimit ht h.limit⟩

/-- All particle numbers share the same comparison density. Each law is
prescribed initially and has finite entropy. -/
structure InitialFamily (p : ∀ N : ℕ, (Fin N → Cell d) → ℝ)
    (ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ) (r v : ℝ → Cell d → ℝ)
    (e : Fin d → E) (F : Cell d → E) (f : Cell d → ℝ) (κ : KernelDistribution d)
    (T σ c : ℝ) (τ : ℕ → ℝ)
    (Regular : (ℝ → Cell d → ℝ) → Prop := fun a => TorusReference a T c) : Prop
    extends SelectedFamily ρ ρ r v e F f κ T σ c τ Regular where
  solution : ∀ N, 0 < N → ∃ w, Proposition1Solution (p N) (ρ N) w e F f κ (τ N) (τ N) T
  finite : ∀ N, 0 < N → absoluteKL (Measure.pi fun _ => torusVolume d) (p N) ≠ ∞

/-- The particle diffusivities may be arbitrary positive numbers. The
linear estimate applies where the diffusivity is at least σ. -/
theorem theorem1_family_from_initial_of_multiplier (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → absoluteKL (Measure.pi fun _ => torusVolume d) (p N) ≠ ∞) :
    ∃ v ρ, InitialFamily p ρ r v e F f κ T σ c τ := by
  obtain ⟨v,hv⟩ := theorem1_quadratic_uniform hT hc e hk hd hF hr (referenceExponent_mem d) heq
  obtain ⟨ρ, w, hw⟩ := proposition1_family_of_multiplier hT e hk hd hF hb hτ hn hm h₀
  refine ⟨v, ρ, ⟨hv.toReferenceVersion, hT, hσ, hv.regularity, hv.equation, ?_⟩,
    fun N hi => ⟨w N, hw.particle N hi⟩, h₀⟩
  intro N hi
  exact (hw.particle N hi).selected hi hT (hτ N hi) hσ hc e hk hd hF hr
    (referenceExponent_mem d) heq hv

theorem theorem1_family_from_initial (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → absoluteKL (Measure.pi fun _ => torusVolume d) (p N) ≠ ∞) :
    ∃ v ρ, InitialFamily p ρ r v e F f κ T σ c τ :=
  theorem1_family_from_initial_of_multiplier hT hσ hc e hk hd hF
    (FieldMultiplier.of_top e hb) hr heq hτ hn hm h₀

end JabinWang
