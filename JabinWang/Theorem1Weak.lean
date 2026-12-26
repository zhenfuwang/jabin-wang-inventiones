import JabinWang.WeakLiouville

/-!
# Theorem 1 from weak testing and distributional divergence

The endpoint hypotheses describe the tests of the particle equation,
the one-particle equation and the entropy inequality. The time integral
of the reduced interaction and its integrability are derived together.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ}

/-- Conditional relative entropy estimate of Theorem 1. The singular drift
acts by distributional duality with a bounded matrix potential. The
approximation and divergence hypotheses are recorded in `WeakLiouvilleStep`. -/
theorem theorem1_of_weak_testing {ν : Measure X} [IsProbabilityMeasure ν]
    {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {u : Fin N → ℝ × (Fin N → X) → E}
    {e : Fin d → E} {P : ℝ → InteractionFields X d}
    {R : ReferenceEquation X E} {T : LiouvilleTests X E N d} {δ : ℝ → ℝ}
    {t β σ σN K E₀ D c G A : ℝ}
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂(Measure.pi fun _ => ν)) = 1)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    (h₀ : logPairing (Measure.pi fun _ => ν) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds ν K G A)
    (hH : IntervalIntegrable (fun s => particleEntropy ν (ρ s) (r s)) volume 0 t)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hweak : ∀ s ∈ Icc 0 t, WeakLiouvilleStep ν ρ r u e P R T σ σN s (δ s)) :
    let M := theorem1Constant d β E₀ D c G A
    particleEntropy ν (ρ t) (r t) ≤ Real.exp (M * (K + K ^ 2) * t) *
      (particleEntropy ν (ρ 0) (r 0) + 1 / N + M * (1 + t * (1 + K ^ 2)) * |σ - σN|) := by
  let J := fun s => weakIntegralsAt ν ρ r u e P R s (δ s)
  have hstep (s : ℝ) (hs : s ∈ Icc 0 t) := by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hr (q : ℝ) (hq : q ∈ Icc 0 s) :
        (∀ z, 0 < r q z) ∧ Measurable (r q) ∧ (∫ z, r q z ∂ν) = 1 := by
      obtain ⟨hr0, hrm, hr1⟩ := href q (hsub hq)
      exact ⟨fun z => hc.trans_le (hr0 z), hrm, hr1⟩
    exact (hweak s hs).toWeakFieldStep hN hs.1 he hK hm hρ
      (fun q hq => hmass q (hsub hq)) hr (fun q hq => (hP q (hsub hq)).firstOrder)
      (fun q hq => hdiv q (hsub hq))
  exact theorem1_of_field_identities (ν := ν) (ρ := ρ) (r := r) (P := P) (u := u)
    (σ := σ) (σN := σN) (J := J) hN ht hβ hσ hK hE hD hc hA he hm hρ hmass href h₀ hP hH
    (hstep t (right_mem_Icc.mpr ht)).2 (fun s hs => (hstep s hs).1)

end JabinWang
