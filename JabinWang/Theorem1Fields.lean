import JabinWang.FieldScores
import JabinWang.WeakFieldStep

/-!
# Theorem 1 after the weak integrations by parts

This version takes the two bounded potentials of Section 2.6 and the
reference derivatives. The hypotheses are qualitative integration
identities and bounds on the input fields. The Young estimates, the
score budget, both exponential estimates and Grönwall are applied inside
the proof. The PDE derivation of the identities is still required.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ}

/-- The interaction after spatial integration by parts at each time. -/
noncomputable def reducedInteraction (ν : Measure X) (ρ : ℝ → (Fin N → X) → ℝ)
    (r : ℝ → X → ℝ) (u : Fin N → ℝ × (Fin N → X) → E)
    (e : Fin d → E) (P : ℝ → InteractionFields X d) (s : ℝ) : ℝ :=
  (P s).spatialInteraction ν (ρ s) (r s) e
    (fun i x => u i (s, x) - referenceScore e r P i (s, x))

/-- A common constant for the interaction and viscosity estimates.
It depends on the dimension, lower diffusivity, initial entropy per
particle, divergence bound, density lower bound and derivative bounds. -/
noncomputable def theorem1Constant (d : ℕ) (β E₀ D c G A : ℝ) : ℝ :=
  max (diffusionConstant d β E₀ (d * (G / c)) D)
    (interactionConstant d β (G / c) (max 1 (1 / c) * A))

/-- The conditional estimate on a normalized base space, with the kernel
size `K` controlling every component of the two bounded potentials.
The weak input uses the expression after integration by parts, including
the full empirical average. No Fisher or interaction bound is assumed. -/
theorem theorem1_of_field_identities {ν : Measure X} [IsProbabilityMeasure ν]
    {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {u : Fin N → ℝ × (Fin N → X) → E}
    {e : Fin d → E} {P : ℝ → InteractionFields X d} {J : ℝ → WeakIntegrals}
    {t β σ σN K E₀ D c G A : ℝ}
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂(Measure.pi fun _ => ν)) = 1)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    (h₀ : logPairing (Measure.pi fun _ => ν) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds ν K G A)
    (hH : IntervalIntegrable (fun s => particleEntropy ν (ρ s) (r s)) volume 0 t)
    (hI : IntervalIntegrable (reducedInteraction ν ρ r u e P) volume 0 t)
    (hweak : ∀ s ∈ Icc 0 t, WeakFieldStep (Measure.pi fun _ => ν) ρ
      (fun q => productDensity N (r q)) u (referenceScore e r P) (empiricalPotential e P)
      (reducedInteraction ν ρ r u e P) σ σN s D (J s)) :
    let M := theorem1Constant d β E₀ D c G A
    particleEntropy ν (ρ t) (r t) ≤ Real.exp (M * (K + K ^ 2) * t) *
      (particleEntropy ν (ρ 0) (r 0) + 1 / N + M * (1 + t * (1 + K ^ 2)) * |σ - σN|) := by
  intro M
  let v : Fin N → ℝ × (Fin N → X) → E := referenceScore e r P
  let F := spatialFisher (Measure.pi fun _ => ν) ρ (u - v)
  have hMc : diffusionConstant d β E₀ (d * (G / c)) D ≤ M := le_max_left _ _
  have hMi : interactionConstant d β (G / c) (max 1 (1 / c) * A) ≤ M := le_max_right _ _
  have hM : 0 ≤ M := le_trans (by unfold diffusionConstant; positivity) hMc
  have hend := hweak t (right_mem_Icc.mpr ht)
  have hF : IntervalIntegrable F volume 0 t :=
    (scoreEnergy_sub_eq_integral_spatialFisher ht hm hρ hend.particle hend.reference).2
  refine theorem1_of_weak_identities (ν := ν) (ρ := ρ) (r := r) (u := u) (v := v)
    (σ := σ) (σN := σN) (F := F) (I := reducedInteraction ν ρ r u e P)
    hN ht hβ hσ hM hK hH hI hF hmass ?_ ?_ ?_
  · intro s hs
    obtain ⟨hr, hrm, hr1⟩ := href s hs
    exact ⟨fun z => hc.le.trans (hr z), hrm, hr1⟩
  · intro s hs
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    refine (hweak s hs).toEntropyStep hN hs.1 hβ hσ hE hD hMc hm hρ
      (fun q hq => hmass q (hsub hq)) h₀ ?_ ?_
    · exact fun i q hq => referenceScore_bound he (hP q (hsub hq)).firstOrder hc (href q (hsub hq)).1 i
    · exact fun i q hq => empiricalPotential_bound he (hP q (hsub hq)).firstOrder i
  · have hu := ae_integrable_spatial_score (u := u - v) hm hρ
      (fun i => (hend.particle i).sub (hend.reference i))
    filter_upwards [hu, ae_restrict_mem measurableSet_Icc] with s hscores hs
    obtain ⟨hr, hrm, hr1⟩ := href s hs
    exact spatial_reduction (w := u - v) (P := P) (r := r) (s := s)
      he hβ hK hA hc hr hrm hr1 (hP s hs) (hweak s hs).endpoint (hmass s hs) hscores rfl hMi

end JabinWang
