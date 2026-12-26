import JabinWang.EntropyEvolution
import JabinWang.EntropyStep
import JabinWang.InteractionSplit
import JabinWang.ProductDensity

/-!
# The conditional entropy estimate of Theorem 1

This file connects the weak entropy identities, the exponential estimates of
Theorems 3 and 4, and the time comparison. Constructing the weak identities
and the two interaction decompositions from the PDE remains an analytic task.
-/

namespace JabinWang
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {N : ℕ}

/-- Equation (11) for a joint density and a one-particle reference density. -/
noncomputable def particleEntropy (ν : Measure X) (ρ : (Fin N → X) → ℝ) (r : X → ℝ) : ℝ :=
  normalizedRelativeEntropy N (Measure.pi fun _ => ν) ρ (productDensity N r)

/-- The fixed-time reduction required after integration by parts in Lemmas 3
and 4. Each remainder consists of squared fluctuations and a signed pair
average. The coefficient comparison is the norm bound in Section 2.6. -/
def InteractionReduction (ν : Measure X) (ρ : (Fin N → X) → ℝ) (r : X → ℝ)
    (I F β C : ℝ) : Prop :=
  0 ≤ F ∧ ∃ P Q : InteractionSplit (ν.withDensity fun x => ENNReal.ofReal (r x)),
    let f := fun x => ρ x / productDensity N r x
    I ≤ β / 2 * F + P.remainder f + Q.remainder f ∧ P.coefficient + Q.coefficient ≤ C

variable {ν : Measure X} [SigmaFinite ν]

/-- The shifted entropy controls both interactions after absorbing dissipation. -/
theorem InteractionReduction.bound {ρ : (Fin N → X) → ℝ} {r : X → ℝ} {I F β C : ℝ}
    (h : InteractionReduction ν ρ r I F β C) (hN : 0 < N) (hβ : 0 ≤ β)
    (he : EntropyEndpoint (Measure.pi fun _ => ν) ρ (productDensity N r))
    (hmρ : ∫ x, ρ x ∂(Measure.pi fun _ => ν) = 1)
    (hr : ∀ x, 0 ≤ r x) (hrm : Measurable r) (hmr : ∫ x, r x ∂ν = 1) :
    I - β * F ≤ C * (particleEntropy ν ρ r + 1 / (N : ℝ)) := by
  haveI := isProbabilityMeasure_withDensity_of_mass hr hmr
  obtain ⟨hF, P, Q, hi, hc⟩ := h
  have hm := integral_productDensity N hmr
  have hf := finiteEntropyDensity_ratio he.nonneg he.reference_nonneg hmρ hm
    he.support he.integrable_log_ratio
  have hprod := withDensity_productDensity N hr hrm hmr
  rw [hprod] at hf
  have hle := interaction_le hf hN hβ hF P Q hi hc
  rw [← hprod, normalizedEntropy_ratio_eq he.reference_nonneg hm he.support] at hle
  exact hle

/-- Theorem 1 under the weak identities and the analytic kernel reduction.

Here `K` denotes the norm of the interaction and `β` a positive lower bound
for particle diffusivity. `M` bounds the normalized score budget in (31)
and the explicit coefficients of the two decompositions in Section 2.6.
The hypotheses do not include an entropy growth inequality. -/
theorem theorem1_of_weak_identities {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {u v : Fin N → ℝ × (Fin N → X) → E}
    {I F : ℝ → ℝ} {t β σ σN M K : ℝ}
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hH : IntervalIntegrable (fun s => particleEntropy ν (ρ s) (r s)) volume 0 t)
    (hI : IntervalIntegrable I volume 0 t) (hF : IntervalIntegrable F volume 0 t)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂(Measure.pi fun _ => ν)) = 1)
    (href : ∀ s ∈ Icc 0 t, (∀ x, 0 ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    (hweak : ∀ s ∈ Icc 0 t, EntropyStep (Measure.pi fun _ => ν) ρ
      (fun w => productDensity N (r w)) u v I F σ σN s (M * (1 + s * (1 + K ^ 2))))
    (hsplit : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      InteractionReduction ν (ρ s) (r s) (I s) (F s) β (M * (K + K ^ 2))) :
    particleEntropy ν (ρ t) (r t) ≤ Real.exp (M * (K + K ^ 2) * t) *
      (particleEntropy ν (ρ 0) (r 0) + 1 / N + M * (1 + t * (1 + K ^ 2)) * |σ - σN|) := by
  refine theorem1_of_entropy_balance (N := N) (β := β) (σ := σ) (σN := σN)
    (H := fun s => particleEntropy ν (ρ s) (r s)) (I := I) (F := F)
    ht hM hK hH hI hF ?_ ?_
  · intro s hs
    exact (hweak s hs).balance (hweak 0 (left_mem_Icc.mpr ht)).endpoint hN hσ
  · filter_upwards [hsplit, ae_restrict_mem measurableSet_Icc] with s h hs
    obtain ⟨hr, hrm, hmr⟩ := href s hs
    exact h.bound hN hβ.le (hweak s hs).endpoint (hmass s hs) hr hrm hmr

end JabinWang
