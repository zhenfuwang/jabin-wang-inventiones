import JabinWang.Theorem1AE

/-!
# Time integrability of the relative entropy

The entropy inequality and the weak divergence pairing control the particle
entropy uniformly at good times. A bounded log reference density controls
the cross term. Joint measurability then gives time integrability without
a separate assumption on the entropy curve.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {ν : Measure X} [IsProbabilityMeasure ν]
  {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {u : Fin N → ℝ × (Fin N → X) → E}
  {e : Fin d → E} {P : ℝ → InteractionFields X d}
  {R : ReferenceEquation X E} {T : LiouvilleTests X E N d}
  {t β σ σN K D G B : ℝ}

/-- At a good time the diffusion absorbs the score in the empirical divergence. -/
theorem entropy_bound_of_dissipation {s δ : ℝ}
    (hs : s ∈ Icc 0 t) (hβ : 0 < β) (hσ : β ≤ σN) (hD : 0 ≤ D) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂(Measure.pi fun _ => ν)) = 1)
    (hP : ∀ q ∈ Icc 0 t, (P q).FirstOrderBounds K G)
    (hent : Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => ν))
    (hu : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hemp : ∀ i, MemLp (empiricalPotential e P i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hpair : DensityDivergencePairing (Measure.pi fun _ => ν) ρ s u (empiricalPotential e P) δ)
    (hext : Integrable (liftSum N R.divF) (particleLaw (Measure.pi fun _ => ν) ρ s))
    (hdiss : logPairing (Measure.pi fun _ => ν) (ρ s) (ρ s) +
      σN * scoreEnergy (particleLaw (Measure.pi fun _ => ν) ρ s) u ≤
        logPairing (Measure.pi fun _ => ν) (ρ 0) (ρ 0) -
          (∫ z, liftSum N R.divF z ∂particleLaw (Measure.pi fun _ => ν) ρ s) - δ)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D) :
    ‖logPairing (Measure.pi fun _ => ν) (ρ s) (ρ s)‖ ≤
      logPairing (Measure.pi fun _ => ν) (ρ 0) (ρ 0) + N * t * ((d * K) ^ 2 / (2 * β) + D) := by
  have hp : FiniteEntropyDensity (Measure.pi fun _ => ν) (ρ s) :=
    ⟨ae_of_all _ (hρ s), hmass s hs, hent⟩
  have hpos : 0 ≤ logPairing (Measure.pi fun _ => ν) (ρ s) (ρ s) := by
    simpa [normalizedEntropy, logPairing] using hp.normalizedEntropy_nonneg 1
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hmass' := fun q hq => hmass q (hsub hq)
  have hF := external_divergence_le hs.1 hm hρ hmass'
    (fun q hq => hdiv q (hsub hq)) hext
  have hw := scoreEnergy_le_of_bound hs.1 hm hρ hmass' hemp
    (fun i q hq => empiricalPotential_bound he (hP q (hsub hq)) i)
  have hW := div_le_div_of_nonneg_right hw (by positivity : 0 ≤ 2 * β)
  rw [mul_div_assoc] at hW
  have htime := mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hdiff := mul_le_mul_of_nonneg_right (show β / 2 ≤ σN by linarith)
    (scoreEnergy_nonneg (particleLaw (Measure.pi fun _ => ν) ρ s) u)
  linarith only [hdiss, hpair.score hm hρ, hF, hW, hdiff,
    scoreCross_young hβ hu hemp,
    mul_le_mul_of_nonneg_right htime (by positivity : 0 ≤ (d * K) ^ 2 / (2 * β) + D)]

theorem WeakLiouvilleStep.entropy_bound {s δ : ℝ}
    (h : WeakLiouvilleStep ν ρ r u e P R T σ σN s δ)
    (hs : s ∈ Icc 0 t) (hβ : 0 < β) (hσ : β ≤ σN) (hD : 0 ≤ D) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 t, (∫ x, ρ q x ∂(Measure.pi fun _ => ν)) = 1)
    (hP : ∀ q ∈ Icc 0 t, (P q).FirstOrderBounds K G)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D) :
    ‖logPairing (Measure.pi fun _ => ν) (ρ s) (ρ s)‖ ≤
      logPairing (Measure.pi fun _ => ν) (ρ 0) (ρ 0) + N * t * ((d * K) ^ 2 / (2 * β) + D) :=
  entropy_bound_of_dissipation hs hβ hσ hD he hm hρ hmass hP h.entropy h.particle
    h.empirical h.empirical_div h.external h.dissipation hdiv

/-- The weak entropy inequality at almost every time suffices for the
time-integrability input of the Gronwall argument. -/
theorem particleEntropy_intervalIntegrable {δ : ℝ → ℝ}
    (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hD : 0 ≤ D) (he : Orthonormal ℝ e)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂(Measure.pi fun _ => ν)) = 1)
    (href : ∀ s ∈ Icc 0 t, ∀ x, 0 < r s x)
    (hlog : Measurable (fun z : ℝ × X => Real.log (r z.1 z.2)))
    (hb : ∀ q ∈ Icc 0 t, ∀ x, ‖Real.log (r q x)‖ ≤ B)
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hweak : ∀ᵐ s ∂volume.restrict (Icc 0 t), WeakLiouvilleStep ν ρ r u e P R T σ σN s (δ s)) :
    IntervalIntegrable (fun s => particleEntropy ν (ρ s) (r s)) volume 0 t := by
  let m := Measure.pi (fun _ : Fin N => ν)
  let L (z : ℝ × (Fin N → X)) := ∑ i, Real.log (r z.1 (z.2 i))
  have hL : Measurable L := by
    apply Finset.measurable_sum
    intro i _
    exact hlog.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  let S (s : ℝ) := logPairing m (ρ s) (ρ s)
  let Q (s : ℝ) := ∫ x, ρ s x * L (s, x) ∂m
  have hS : StronglyMeasurable S := (hm.mul hm.log).stronglyMeasurable.integral_prod_right'
  have hQ : StronglyMeasurable Q := (hm.mul hL).stronglyMeasurable.integral_prod_right'
  let C := S 0 + N * t * ((d * K) ^ 2 / (2 * β) + D)
  have hsq : IntegrableOn (fun s => S s - Q s) (Icc 0 t) volume := by
    refine (integrable_const (C + N * B)).mono' (hS.sub hQ).aestronglyMeasurable ?_
    filter_upwards [hweak, ae_restrict_mem measurableSet_Icc] with s hw hs
    refine (norm_sub_le _ _).trans (add_le_add
      (hw.entropy_bound hs hβ hσ hD he hm hρ hmass hP hdiv) ?_)
    have hi := integrable_of_integral_eq_one (hmass s hs)
    refine (norm_integral_le_of_norm_le (hi.mul_const (N * B)) ?_).trans_eq ?_
    · filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (hρ s x)]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun i _ => hb s hs (x i)).trans_eq (by simp))) (hρ s x)
    · rw [integral_mul_const, hmass s hs, one_mul]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  refine (hsq.div_const (N : ℝ)).congr ?_
  filter_upwards [hweak, ae_restrict_mem measurableSet_Icc] with s hw hs
  have hp (x : Fin N → X) : 0 < productDensity N (r s) x :=
    Finset.prod_pos fun i _ => href s hs (x i)
  obtain ⟨_, _, htr, _⟩ := hw.closure
  have hend : EntropyEndpoint m (ρ s) (productDensity N (r s)) :=
    ⟨ae_of_all _ (hρ s), ae_of_all _ fun x => (hp x).le,
      ae_of_all _ fun x hx => ((hp x).ne' hx).elim, hw.entropy,
      memLp_one_iff_integrable.mp (htr s (by simp)).limit⟩
  have hq : Q s = logPairing m (ρ s) (productDensity N (r s)) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [log_productDensity (fun i => href s hs (x i))]
  change (S s - Q s) / (N : ℝ) = normalizedRelativeEntropy N m (ρ s) (productDensity N (r s))
  rw [normalizedRelativeEntropy_split hend, hq]

end JabinWang
