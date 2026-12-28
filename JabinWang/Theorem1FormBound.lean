import JabinWang.Proposition1FormBound
import JabinWang.Theorem1FromForms

/-!
# Theorem 1 from arbitrary initial laws at the weak critical exponent
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ} {G : ℕ → Cell d → E}

/-- All hypotheses on the particle system are imposed on its coefficients
and initial law. The same solution works for all reference densities,
background shifts, spatial observables and particle labels. -/
theorem theorem1_from_initial_of_form_bound (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hb : FormMultiplier (fun x => ‖F x‖))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Theorem1Solution p ρ w e F f κ σ σN T ∧
      ShiftedControl p ρ T (currentCoefficient N κ f σN T) := by
  obtain ⟨ρ,w,h,hi,hu⟩ := proposition1_of_form_bound hN hT hσ hle e hk hd hF hb hn hm h₀
  exact ⟨ρ,w,h.theorem1 hN hT hσ hle e hk hd hF hi,hu⟩

/-- A distribution function bound is enough at or above d / 2 for
exponents strictly larger than one. -/
theorem theorem1_from_initial_of_weak_tail (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hdim : 1 < d) {r B : ℝ} (hr : 1 < r) (hle' : (d:ℝ) / 2 ≤ r)
    (hb : WeakTail (torusVolume d) r (fun x => ‖F x‖) B)
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Theorem1Solution p ρ w e F f κ σ σN T ∧
      ShiftedControl p ρ T (currentCoefficient N κ f σN T) :=
  theorem1_from_initial_of_form_bound hN hT hσ hle e hk hd hF
    (hb.formMultiplier_of_ge hdim hr hle') hn hm h₀

/-- Weak L^(d/2), with no smallness, directional or symmetry condition.
In particular the kernel can couple different coordinates of the field. -/
theorem theorem1_from_initial_weak_critical (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hdim : 2 < d) {B : ℝ}
    (hb : WeakTail (torusVolume d) ((d:ℝ)/2) (fun x => ‖F x‖) B)
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Theorem1Solution p ρ w e F f κ σ σN T ∧
      ShiftedControl p ρ T (currentCoefficient N κ f σN T) :=
  theorem1_from_initial_of_form_bound hN hT hσ hle e hk hd hF
    (hb.formMultiplier hdim) hn hm h₀

end JabinWang
