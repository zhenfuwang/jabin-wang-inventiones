import JabinWang.CriticalLaws

/-!
# Corollary 1 for the solutions constructed at critical regularity
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {T σ σN c θ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {r v : ℝ → Cell d → ℝ}
  {τ : ℕ → ℝ} {p : ∀ N : ℕ, (Fin N → Cell d) → ℝ}
  {e : Fin d → E} {ρ : ∀ N : ℕ, ℝ → (Fin N → Cell d) → ℝ}

  {w : ∀ N : ℕ, Fin N → ℝ × (Fin N → Cell d) → E} {P : Set ℝ}

theorem theorem1_family_from_relative_of_form_bound (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖))
    (hr : TorusReference r T c P) (hp : referenceExponent d ∈ P)
    (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → particleKL (torusVolume d) (p N) (r 0) ≠ ∞) :
    ∃ ρ w v, CriticalLaws p ρ w e F f κ T τ ∧
      InitialFamily p ρ r v e F f κ T σ c τ (fun a => TorusReference a T c P) := by
  obtain ⟨_,hu⟩ := theorem1_quadratic_uniform hT hc e hk hd hF hr hp heq
  obtain ⟨ρ,w,h⟩ := proposition1_family_of_form_bound hT e hk hd hF hb hτ hn hm
    (fun N hi => (hu.finite_iff hT.le hi (hn N hi) (hm N hi)).mp (h₀ N hi))
  obtain ⟨v,hv⟩ := h.toInitialLaws.compare hσ hc e hk hd hF hr hp heq
  exact ⟨ρ,w,v,h,hv⟩

/-- The same family works for fixed marginals and for every admissible
sequence of growing orders. The diffusivities can approach from either side. -/
theorem corollary1_from_initial_of_form_bound (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖))
    (hr : TorusReference r T c P) (hp : referenceExponent d ∈ P)
    (heq : CompactFluxEquation κ F r e σ T)
    (hτ : ∀ N, 0 < N → 0 < τ N)
    (hn : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p N x)
    (hm : ∀ N, 0 < N → (∫ x, p N x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : ∀ N, 0 < N → particleKL (torusVolume d) (p N) (r 0) ≠ ∞)
    (hlim : Tendsto τ atTop (𝓝 σ))
    (hi : Tendsto (fun N => particleKL (torusVolume d) (p N) (r 0)) atTop (𝓝 0)) :
    ∃ ρ w v, CriticalLaws p ρ w e F f κ T τ ∧
      InitialFamily p ρ r v e F f κ T σ c τ (fun a => TorusReference a T c P) ∧
      Tendsto (fun N => intervalKL (ρ N) v T) atTop (𝓝 0) ∧
      ((∀ᶠ N in atTop, ExchangeableDensity (torusVolume d) (p N)) →
        (∀ k, 0 < k → Tendsto (fun N => intervalMarginalError k (ρ N) v T) atTop (𝓝 0)) ∧
        ∀ m : ℕ → ℕ, (∀ᶠ N in atTop, 0 < m N) →
          Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 0) →
          Tendsto (fun N => m N * (particleKL (torusVolume d) (p N) (r 0)).toReal) atTop (𝓝 0) →
          Tendsto (fun N => m N * (σ - τ N) ^ 2) atTop (𝓝 0) →
          Tendsto (fun N => intervalMarginalError (m N) (ρ N) v T) atTop (𝓝 0)) := by
  obtain ⟨ρ,w,v,h,hv⟩ := theorem1_family_from_relative_of_form_bound hT hσ hc e hk hd hF
    hb hr hp heq hτ hn hm h₀
  exact ⟨ρ,w,v,h,hv,hv.entropy_tendsto hlim hi,fun he =>
    ⟨hv.chaos hlim hi he,fun _ => hv.growing hlim he⟩⟩

end JabinWang
