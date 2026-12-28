import JabinWang.Proposition1Existence
import JabinWang.ExistenceSymmetric

/-!
# Existence with exchangeability for symmetric data
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ}

/-- Symmetric initial densities admit a symmetric entropy solution.
This specifies the choice of solution without assuming uniqueness. -/
theorem proposition1_exchangeable_of_multiplier (hT : 0 ≤ T) (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hp : Measurable p) (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞)
    (hx : ExchangeableDensity (torusVolume d) p) :
    ∃ ρ : ℝ → (Fin N → Cell d) → ℝ,
      ρ 0 = p ∧ EntropySolution ρ e F f κ σN T ∧ ExchangeableOn ρ T := by
  obtain ⟨W,U,hs⟩ := kernel_decomposition hk hd
  let L : Existence.System d E := ⟨σN,hσ,e,he,F,f,hb,hF,κ,W,U,_,hs⟩
  let P : Existence.Initial N d := ⟨p,hp,hn,hm,h₀⟩
  obtain ⟨v,hv,hx'⟩ := L.exists_symmetric_evolution P hT hx
  exact ⟨Existence.density P v, Existence.density_initial P v, ⟨L.vector v, hv.solution⟩,hx'⟩

theorem proposition1_exchangeable (hT : 0 ≤ T) (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hp : Measurable p) (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞)
    (hx : ExchangeableDensity (torusVolume d) p) :
    ∃ ρ : ℝ → (Fin N → Cell d) → ℝ,
      ρ 0 = p ∧ EntropySolution ρ e F f κ σN T ∧ ExchangeableOn ρ T :=
  proposition1_exchangeable_of_multiplier hT hσ he hk hd hF
    (FieldMultiplier.of_top e hb) hp hn hm h₀ hx

theorem proposition1_choice_of_multiplier (hT : 0 ≤ T) (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : FieldMultiplier F e)
    (hp : Measurable p) (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ : ℝ → (Fin N → Cell d) → ℝ,
      ρ 0 = p ∧ EntropySolution ρ e F f κ σN T ∧
        (ExchangeableDensity (torusVolume d) p → ExchangeableOn ρ T) := by
  by_cases hx : ExchangeableDensity (torusVolume d) p
  · obtain ⟨ρ,hρ,hs,he'⟩ := proposition1_exchangeable_of_multiplier hT hσ he hk hd hF hb hp hn hm h₀ hx
    exact ⟨ρ,hρ,hs,fun _ => he'⟩
  obtain ⟨ρ,hρ,hs⟩ := proposition1_exists_of_multiplier hT hσ he hk hd hF hb hp hn hm h₀
  exact ⟨ρ,hρ,hs,fun h => (hx h).elim⟩

theorem proposition1_choice (hT : 0 ≤ T) (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hb : MemLp F ∞ (torusVolume d))
    (hp : Measurable p) (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ : ℝ → (Fin N → Cell d) → ℝ,
      ρ 0 = p ∧ EntropySolution ρ e F f κ σN T ∧
        (ExchangeableDensity (torusVolume d) p → ExchangeableOn ρ T) :=
  proposition1_choice_of_multiplier hT hσ he hk hd hF (FieldMultiplier.of_top e hb) hp hn hm h₀

end JabinWang
