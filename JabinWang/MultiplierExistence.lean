import JabinWang.Theorem1Existence
import JabinWang.CurrentEquation

/-!
# Proposition 1 and Theorem 1 with a bounded potential for the centered speed
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {T σ σN : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {p : (Fin N → Cell d) → ℝ} {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}

/-- Terminal testing in Proposition 1 implies a finite current for
every particle, including for solutions obtained by other methods. -/
theorem Proposition1Solution.current (e : OrthonormalBasis (Fin d) ℝ E)
    (h : Proposition1Solution p ρ w e F f κ σ σN T)
    (hF : StronglyMeasurable F) (hT : 0 ≤ T) : ParticleCurrent ρ F T := by
  haveI : IsFiniteMeasure (particleLaw (Measure.pi fun _ => torusVolume d) ρ T) :=
    particleLaw_finite h.measurable h.nonneg h.mass
  exact (h.equation_at T (right_mem_Icc.mpr hT)).current e hF

/-- Neither a bound on the velocity nor a finite drift moment
of the initial density is required. -/
theorem proposition1_of_absolute (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (ha : AbsolutePotential (fun x => ‖F x‖))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Proposition1Solution p ρ w e F f κ σ σN T ∧ ParticleCurrent ρ F T := by
  obtain ⟨ρ,w,h⟩ := proposition1_of_multiplier hN hT hσ hle e hk hd hF
    (FieldMultiplier.of_absolute e hF ha) hn hm h₀
  exact ⟨ρ,w,h,h.current e hF.measurable hT.le⟩

/-- Construct the law before fixing a reference. Theorem 1 holds for
the constructed density, with both estimates on its own traces. -/
theorem theorem1_from_initial_of_absolute (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (ha : AbsolutePotential (fun x => ‖F x‖))
    (hn : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h₀ : absoluteKL (Measure.pi fun _ => torusVolume d) p ≠ ∞) :
    ∃ ρ w, Proposition1Solution p ρ w e F f κ σ σN T ∧ ParticleCurrent ρ F T ∧
      ∀ {r : ℝ → Cell d → ℝ} {c : ℝ}, 0 < c → TorusReference r T c →
        CompactFluxEquation κ F r e σ T → Theorem1 ρ r e F f κ T σ σN c ∧
        ∀ v, ReferenceVersion r v T c → ReferenceEstimates ρ ρ r v κ f T σ σN c := by
  obtain ⟨ρ,w,h,hall⟩ := theorem1_from_initial_of_multiplier hN hT hσ hle e hk hd hF
    (FieldMultiplier.of_absolute e hF ha) hn hm h₀
  refine ⟨ρ,w,h,h.current e hF.measurable hT.le,?_⟩
  intro r c hc hr heq
  exact ⟨theorem1_compact hN hT hσ hle hc e hk hd hF hr heq ⟨w,h.toCompactEntropySolution⟩,
    (hall hσ hc hr (referenceExponent_mem d) heq).2⟩

end JabinWang
