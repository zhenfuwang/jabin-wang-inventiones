import JabinWang.QuadraticDiffusion
import JabinWang.Theorem1AE

/-!
# Propagate the quadratic viscosity bound in time

Keep the shift by 1/N on both sides of Gronwall's inequality. In the
absence of interactions the two shifts cancel, including at time zero.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ}

/-- The shifted estimate, with A the growth rate and b the viscosity
error per unit time. -/
noncomputable def shiftedUpper (N : ℕ) (H₀ A b s : ℝ) : ℝ :=
  Real.exp (A * s) * (H₀ + 1 / N + b * s) - 1 / N

theorem shiftedUpper_continuous (N : ℕ) (H₀ A b : ℝ) :
    Continuous (shiftedUpper N H₀ A b) := by
  unfold shiftedUpper
  fun_prop

theorem shiftedUpper_mono {H₀ A A' b b' s : ℝ} (hH : 0 ≤ H₀) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (ha : A ≤ A') (hb' : b ≤ b') :
    shiftedUpper N H₀ A b s ≤ shiftedUpper N H₀ A' b' s := by
  unfold shiftedUpper
  refine sub_le_sub ?_ le_rfl
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hs))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb' hs)) (by positivity) (by positivity)

/-- The slice estimate may spend any positive amount of relative
Fisher information up to half the particle diffusivity. -/
theorem quadratic_ae_of_reduction {ν : Measure X} [IsProbabilityMeasure ν]
    {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {u : Fin N → ℝ × (Fin N → X) → E}
    {e : Fin d → E} {P : ℝ → InteractionFields X d}
    {R : ReferenceEquation X E} {T : LiouvilleTests X E N d} {δ : ℝ → ℝ}
    {t β σ σN K D c G J : ℝ}
    (hN : 0 < N) (ht : 0 ≤ t) (hσN : 0 < σN) (hβ : β ≤ σN / 2)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hc : 0 < c) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂(Measure.pi fun _ => ν)) = 1)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂ν) = 1)
    (hi : Integrable (fun x => ρ 0 x * Real.log (ρ 0 x)) (Measure.pi fun _ => ν))
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (hred : ∀ᵐ q ∂volume.restrict (Icc 0 t), SpatialEstimate ν ρ r u e P β K J q)
    (hH : IntervalIntegrable (fun s => particleEntropy ν (ρ s) (r s)) volume 0 t)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hweak : ∀ᵐ s ∂volume.restrict (Icc 0 t), WeakLiouvilleStep ν ρ r u e P R T σ σN s (δ s)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy ν (ρ s) (r s) ≤
      shiftedUpper N (particleEntropy ν (ρ 0) (r 0)) (J * (K + K ^ 2))
        (viscosityRate σ σN (d * (G / c))) s := by
  let H := fun s => particleEntropy ν (ρ s) (r s)
  let v : Fin N → ℝ × (Fin N → X) → E := referenceScore e r P
  let F := spatialFisher (Measure.pi fun _ => ν) ρ (u - v)
  let I := reducedInteraction ν ρ r u e P
  let b := viscosityRate σ σN (d * (G / c))
  let A := J * (K + K ^ 2)
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ b := viscosityRate_nonneg _ _ hσN
  have hstep (s : ℝ) (hs : s ∈ Icc 0 t)
      (hw : WeakLiouvilleStep ν ρ r u e P R T σ σN s (δ s)) := by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hr (q : ℝ) (hq : q ∈ Icc 0 s) :
        (∀ z, 0 < r q z) ∧ Measurable (r q) ∧ (∫ z, r q z ∂ν) = 1 :=
      ⟨fun z => hc.trans_le ((href q (hsub hq)).1 z), (href q (hsub hq)).2⟩
    exact hw.toWeakFieldStep hN hs.1 he hK hm hρ
      (fun q hq => hmass q (hsub hq)) hr (fun q hq => hP q (hsub hq))
      (fun q hq => hdiv q (hsub hq))
  have hint : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      H s ≤ H 0 + (0 + b * s) + A * ∫ q in (0 : ℝ)..s, (H q + 1 / (N : ℝ)) := by
    filter_upwards [hweak, ae_restrict_mem measurableSet_Icc] with s hw hs
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hsub' : uIcc 0 s ⊆ uIcc 0 t := by rwa [uIcc_of_le hs.1, uIcc_of_le ht]
    obtain ⟨hend, hI⟩ := hstep s hs hw
    have hF : IntervalIntegrable F volume 0 s :=
      (scoreEnergy_sub_eq_integral_spatialFisher hs.1 hm hρ hend.particle hend.reference).2
    have hinitial : EntropyEndpoint (Measure.pi fun _ => ν) (ρ 0) (productDensity N (r 0)) := by
      have hp (x : Fin N → X) : 0 < productDensity N (r 0) x :=
        Finset.prod_pos fun i _ => hc.trans_le ((href 0 (left_mem_Icc.mpr ht)).1 (x i))
      obtain ⟨_, _, htr, _⟩ := hw.closure
      exact ⟨ae_of_all _ (hρ 0), ae_of_all _ fun x => (hp x).le,
        ae_of_all _ fun x hx => ((hp x).ne' hx).elim, hi,
        memLp_one_iff_integrable.mp (htr 0 (by simp)).limit⟩
    have hbalance := hend.quadratic hinitial hN hs.1 hσN hβ hm hρ
      (fun q hq => hmass q (hsub hq))
      (fun i q hq => referenceScore_bound he (hP q (hsub hq)) hc (href q (hsub hq)).1 i)
    have hu := ae_integrable_spatial_score (u := u - v) hm hρ
      (fun i => (hend.particle i).sub (hend.reference i))
    have hc' : ∀ᵐ q ∂volume.restrict (Icc 0 s), I q - β * F q ≤ A * (H q + 1 / (N : ℝ)) := by
      filter_upwards [hu, ae_restrict_of_ae_restrict_of_subset hsub hweak,
        ae_restrict_of_ae_restrict_of_subset hsub hred, ae_restrict_mem measurableSet_Icc]
        with q hscore hq hbound hqs
      exact hbound J le_rfl (hstep q (hsub hqs) hq).1.endpoint hscore
    have hshift : IntervalIntegrable (fun q => H q + 1 / (N : ℝ)) volume 0 s :=
      (hH.mono_set hsub').add intervalIntegrable_const
    have hbound := intervalIntegral.integral_mono_ae_restrict hs.1
      (hI.sub (hF.const_mul β)) (hshift.const_mul A) hc'
    rw [intervalIntegral.integral_sub hI (hF.const_mul β),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hbound
    rw [zero_add]
    exact hbalance.trans (add_le_add le_rfl hbound)
  filter_upwards [entropy_gronwall_ae ht hb ha hH hint] with s hs
  rw [zero_add] at hs
  exact le_sub_iff_add_le.mpr hs

end JabinWang
