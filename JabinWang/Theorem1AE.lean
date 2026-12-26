import JabinWang.Theorem1Weak
import JabinWang.AlmostEverywhereTime

/-!
# Theorem 1 with the time quantifier of Definition 2

Work on the interval ending at a good time. This supplies the Fisher
and interaction integrals even if the prescribed final time is exceptional.
Only the initial entropy needs a separate trace.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ}

/-- Right hand side of the entropy estimate as a function of time. -/
noncomputable def entropyUpperBound (N : ℕ) (H₀ M K σ σN s : ℝ) : ℝ :=
  Real.exp (M * (K + K ^ 2) * s) * (H₀ + 1 / N + M * (1 + s * (1 + K ^ 2)) * |σ - σN|)

/-- In Remark 2 the divergence bound enters only through the
diffusivity mismatch. -/
noncomputable def divergenceCost (σ σN D : ℝ) : ℝ := if σ = σN then 0 else D

theorem divergenceCost_nonneg {σ σN D : ℝ} (hD : 0 ≤ D) : 0 ≤ divergenceCost σ σN D :=
  by unfold divergenceCost; split <;> simp [hD]

@[simp] theorem divergenceCost_same (σ D : ℝ) : divergenceCost σ σ D = 0 := if_pos rfl

/-- A slice estimate needed only when the entropy and relative Fisher
information at that time are finite. The interaction constant is independent
of the divergence bound in the diffusion estimate. -/
def SpatialEstimate (ν : Measure X) (ρ : ℝ → (Fin N → X) → ℝ)
    (r : ℝ → X → ℝ) (u : Fin N → ℝ × (Fin N → X) → E)
    (e : Fin d → E) (P : ℝ → InteractionFields X d) (β K J q : ℝ) : Prop :=
  ∀ B, J ≤ B →
    EntropyEndpoint (Measure.pi fun _ => ν) (ρ q) (productDensity N (r q)) →
    (∀ i, Integrable (fun x => ρ q x * ‖u i (q, x) - referenceScore e r P i (q, x)‖ ^ 2)
      (Measure.pi fun _ => ν)) →
    reducedInteraction ν ρ r u e P q -
      β * spatialFisher (Measure.pi fun _ => ν) ρ (fun i z => u i z - referenceScore e r P i z) q ≤
      B * (K + K ^ 2) * (particleEntropy ν (ρ q) (r q) + 1 / N)

/-- The Hessian growth argument also provides a slice estimate. -/
theorem spatialEstimate_of_bounds {ν : Measure X} [IsProbabilityMeasure ν]
    {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {u : Fin N → ℝ × (Fin N → X) → E}
    {e : Fin d → E} {P : ℝ → InteractionFields X d} {q β K c G A : ℝ}
    (hN : 0 < N) (he : Orthonormal ℝ e) (hβ : 0 < β) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hc : 0 < c) (hrq : ∀ z, c ≤ r q z)
    (hrm : Measurable (r q)) (hr1 : (∫ z, r q z ∂ν) = 1)
    (hP : (P q).Bounds ν K G A) (hmass : (∫ x, ρ q x ∂(Measure.pi fun _ => ν)) = 1) :
    SpatialEstimate ν ρ r u e P β K (interactionConstant d β (G / c) (max 1 (1 / c) * A)) q := by
  intro B hB hep hscore
  have hsplit := spatial_reduction (w := fun i z => u i z - referenceScore e r P i z) (P := P) (r := r) (s := q)
    (ρ := ρ) (M := B)
    he hβ hK hA hc hrq hrm hr1 hP hep hmass hscore rfl hB
  exact hsplit.bound hN hβ.le hep hmass (fun z => hc.le.trans (hrq z)) hrm hr1

/-- Time integration and Grönwall with any almost everywhere spatial
estimate for the same weak evolution. -/
theorem theorem1_ae_of_reduction {ν : Measure X} [IsProbabilityMeasure ν]
    {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {u : Fin N → ℝ × (Fin N → X) → E}
    {e : Fin d → E} {P : ℝ → InteractionFields X d}
    {R : ReferenceEquation X E} {T : LiouvilleTests X E N d} {δ : ℝ → ℝ}
    {t β σ σN K E₀ D D' c G J : ℝ}
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂(Measure.pi fun _ => ν)) = 1)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    (hi : Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) (Measure.pi fun _ => ν))
    (h₀ : logPairing (Measure.pi fun _ => ν) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (hred : ∀ᵐ q ∂volume.restrict (Icc 0 t), SpatialEstimate ν ρ r u e P β K J q)
    (hH : IntervalIntegrable (fun s => particleEntropy ν (ρ s) (r s)) volume 0 t)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hweak : ∀ᵐ s ∂volume.restrict (Icc 0 t), WeakLiouvilleStep ν ρ r u e P R T σ σN s (δ s))
    (hD' : 0 ≤ D') (hmatch : σ = σN ∨ D' = D) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy ν (ρ s) (r s) ≤
      entropyUpperBound N (particleEntropy ν (ρ 0) (r 0))
        (max (diffusionConstant d β E₀ (d * (G / c)) D') J) K σ σN s := by
  let M := max (diffusionConstant d β E₀ (d * (G / c)) D') J
  let H := fun s => particleEntropy ν (ρ s) (r s)
  let v : Fin N → ℝ × (Fin N → X) → E := referenceScore e r P
  let F := spatialFisher (Measure.pi fun _ => ν) ρ (u - v)
  let B := max (diffusionConstant d β E₀ (d * (G / c)) D) J
  have hMc : diffusionConstant d β E₀ (d * (G / c)) D ≤ B := le_max_left _ _
  have hMc' : diffusionConstant d β E₀ (d * (G / c)) D' ≤ M := le_max_left _ _
  have hMi : J ≤ M := le_max_right _ _
  have hM : 0 ≤ M := le_trans (by unfold diffusionConstant; positivity) hMc'
  let I := reducedInteraction ν ρ r u e P
  have hstep (s : ℝ) (hs : s ∈ Icc 0 t)
      (hw : WeakLiouvilleStep ν ρ r u e P R T σ σN s (δ s)) := by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hr (q : ℝ) (hq : q ∈ Icc 0 s) :
        (∀ z, 0 < r q z) ∧ Measurable (r q) ∧ (∫ z, r q z ∂ν) = 1 := by
      obtain ⟨hr0, hrm, hr1⟩ := href q (hsub hq)
      exact ⟨fun z => hc.trans_le (hr0 z), hrm, hr1⟩
    exact hw.toWeakFieldStep hN hs.1 he hK hm hρ
      (fun q hq => hmass q (hsub hq)) hr (fun q hq => hP q (hsub hq))
      (fun q hq => hdiv q (hsub hq))
  have hint : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      H s ≤ H 0 + M * (1 + s * (1 + K ^ 2)) * |σ - σN| +
        M * (K + K ^ 2) * ∫ q in (0 : ℝ)..s, (H q + 1 / (N : ℝ)) := by
    filter_upwards [hweak, ae_restrict_mem measurableSet_Icc] with s hw hs
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hsub' : uIcc 0 s ⊆ uIcc 0 t := by rwa [uIcc_of_le hs.1, uIcc_of_le ht]
    obtain ⟨hend, hI⟩ := hstep s hs hw
    have hF : IntervalIntegrable F volume 0 s :=
      (scoreEnergy_sub_eq_integral_spatialFisher hs.1 hm hρ hend.particle hend.reference).2
    have hbudget := hend.toEntropyStep hN hs.1 hβ hσ hE hD hMc hm hρ
      (fun q hq => hmass q (hsub hq)) h₀
      (fun i q hq => referenceScore_bound he (hP q (hsub hq)) hc (href q (hsub hq)).1 i)
      (fun i q hq => empiricalPotential_bound he (hP q (hsub hq)) i)
    have hinitial : EntropyEndpoint (Measure.pi fun _ => ν) (ρ 0) (productDensity N (r 0)) := by
      have hp (x : Fin N → X) : 0 < productDensity N (r 0) x :=
        Finset.prod_pos fun i _ => hc.trans_le ((href 0 (left_mem_Icc.mpr ht)).1 (x i))
      obtain ⟨_, _, htr, _⟩ := hw.closure
      exact ⟨ae_of_all _ (hρ 0), ae_of_all _ fun x => (hp x).le,
        ae_of_all _ fun x hx => ((hp x).ne' hx).elim, hi,
        memLp_one_iff_integrable.mp (htr 0 (by simp)).limit⟩
    have hbalance := hbudget.balance hinitial hN hσ
    have hcancel : |σ - σN| * (B * (1 + s * (1 + K ^ 2))) =
        |σ - σN| * (M * (1 + s * (1 + K ^ 2))) := by
      rcases hmatch with hsame | hcost
      · simp [hsame]
      · simp [M, B, hcost]
    rw [hcancel] at hbalance
    refine entropy_integral_bound (H := H) (I := I) (F := F) (β := β) hs.1 (hH.mono_set hsub')
      hI hF hbalance ?_
    have hu := ae_integrable_spatial_score (u := u - v) hm hρ
      (fun i => (hend.particle i).sub (hend.reference i))
    filter_upwards [hu, ae_restrict_of_ae_restrict_of_subset hsub hweak,
      ae_restrict_of_ae_restrict_of_subset hsub hred,
      ae_restrict_mem measurableSet_Icc] with q hscore hq hbound hqs
    exact hbound M hMi (hstep q (hsub hqs) hq).1.endpoint hscore
  have h := entropy_gronwall_ae (H := H) (N := N) (a := M * |σ - σN|)
    (b := M * (1 + K ^ 2) * |σ - σN|) (K := M * (K + K ^ 2))
    ht (by positivity) (by positivity) hH
  have ha (s : ℝ) : M * |σ - σN| + M * (1 + K ^ 2) * |σ - σN| * s =
      M * (1 + s * (1 + K ^ 2)) * |σ - σN| := by ring
  simp_rw [ha] at h
  filter_upwards [h hint] with s hs
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (N : ℝ))).trans hs

/-- The bound used for the Fisher estimate can be dropped from the final
constant when the two diffusivities agree. The common drift cancels before
the interaction estimate is applied. -/
theorem theorem1_ae_with_cost {ν : Measure X} [IsProbabilityMeasure ν]
    {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {u : Fin N → ℝ × (Fin N → X) → E}
    {e : Fin d → E} {P : ℝ → InteractionFields X d}
    {R : ReferenceEquation X E} {T : LiouvilleTests X E N d} {δ : ℝ → ℝ}
    {t β σ σN K E₀ D D' c G A : ℝ}
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂(Measure.pi fun _ => ν)) = 1)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    (hi : Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) (Measure.pi fun _ => ν))
    (h₀ : logPairing (Measure.pi fun _ => ν) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds ν K G A)
    (hH : IntervalIntegrable (fun s => particleEntropy ν (ρ s) (r s)) volume 0 t)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hweak : ∀ᵐ s ∂volume.restrict (Icc 0 t), WeakLiouvilleStep ν ρ r u e P R T σ σN s (δ s))
    (hD' : 0 ≤ D') (hmatch : σ = σN ∨ D' = D) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy ν (ρ s) (r s) ≤
      entropyUpperBound N (particleEntropy ν (ρ 0) (r 0))
        (theorem1Constant d β E₀ D' c G A) K σ σN s := by
  refine theorem1_ae_of_reduction (J := interactionConstant d β (G / c) (max 1 (1 / c) * A))
    (P := P) (r := r) (ρ := ρ) (u := u) (R := R) (T := T) (δ := δ)
    hN ht hβ hσ hK hE hD hc he hm hρ hmass href hi h₀ (fun s hs => (hP s hs).firstOrder)
    ?_ hH hdiv hweak hD' hmatch
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hqt
  obtain ⟨hrq, hrm, hr1⟩ := href q hqt
  exact spatialEstimate_of_bounds hN he hβ hK hA hc hrq hrm hr1 (hP q hqt) (hmass q hqt)

/-- Relative entropy estimate for almost every time, without a terminal
dissipation inequality or continuity of the entropy. -/
theorem theorem1_of_ae_weak_testing {ν : Measure X} [IsProbabilityMeasure ν]
    {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {u : Fin N → ℝ × (Fin N → X) → E}
    {e : Fin d → E} {P : ℝ → InteractionFields X d}
    {R : ReferenceEquation X E} {T : LiouvilleTests X E N d} {δ : ℝ → ℝ}
    {t β σ σN K E₀ D c G A : ℝ}
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂(Measure.pi fun _ => ν)) = 1)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    (hi : Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) (Measure.pi fun _ => ν))
    (h₀ : logPairing (Measure.pi fun _ => ν) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds ν K G A)
    (hH : IntervalIntegrable (fun s => particleEntropy ν (ρ s) (r s)) volume 0 t)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hweak : ∀ᵐ s ∂volume.restrict (Icc 0 t), WeakLiouvilleStep ν ρ r u e P R T σ σN s (δ s)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy ν (ρ s) (r s) ≤
      entropyUpperBound N (particleEntropy ν (ρ 0) (r 0))
        (theorem1Constant d β E₀ D c G A) K σ σN s := by
  exact theorem1_ae_with_cost hN ht hβ hσ hK hE hD hc hA he hm hρ hmass href hi h₀ hP
    hH hdiv hweak hD (Or.inr rfl)

end JabinWang
