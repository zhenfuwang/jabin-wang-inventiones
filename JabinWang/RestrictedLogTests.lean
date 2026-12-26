import JabinWang.TorusLogMoments

/-!
# Logarithmic tests from an extension of the reference fields

A regular extension across the time endpoints is used only to construct
the smooth periodic approximants. The particle law sees the original
fields on the integration interval, and the two endpoint pairings agree
there pointwise. The PDE and the entropy estimate use the original data.
-/

namespace JabinWang
open MeasureTheory Set Filter InteractionFields
open scoped ENNReal

/-- Changing the limit on a null set preserves strong approximation. -/
theorem LpApproximation.congr_limit {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {p : ℝ≥0∞} {g : ℕ → Ω → F} {f f' : Ω → F}
    (h : LpApproximation μ p g f') (heq : f' =ᵐ[μ] f) : LpApproximation μ p g f := by
  refine ⟨h.terms, (memLp_congr_ae heq).mp h.limit, h.converges.congr' ?_⟩
  refine Eventually.of_forall fun n => eLpNorm_congr_ae ?_
  filter_upwards [heq] with x hx
  simp only [Pi.sub_apply, hx]

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r r' : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P P' : ℝ → InteractionFields (Cell d) d} {R R' : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {s t β σ σN K E₀ D c G A : ℝ}

/-- The approximating sequence remains admissible for any original fields
agreeing with their extension on the closed time interval. -/
theorem LogTestClosure.restrict {T : LiouvilleTests (Cell d) E N d}
    (h : LogTestClosure (torusVolume d) ρ r' P' e R' T s)
    (hs : s ∈ Icc 0 t) (hr : EqOn r' r (Icc 0 t)) (hP : EqOn P' P (Icc 0 t))
    (hd : EqOn R'.dt R.dt (Icc 0 t)) :
    LogTestClosure (torusVolume d) ρ r P e R T s := by
  obtain ⟨S, hS, htr, ht, hg, hH⟩ := h
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have htime : ∀ᵐ z ∂particleLaw m ρ s, z.1 ∈ Icc 0 t :=
    (particleLaw_time m ρ s).mono fun _ hz => Icc_subset_Icc_right hs.2 hz
  refine ⟨S, hS, ?_, ht.congr_limit ?_, fun i => (hg i).congr_limit ?_,
    fun i k => (hH i k).congr_limit ?_⟩
  · intro q hq
    have hsub : ({0, s} : Set ℝ) ⊆ Icc 0 t := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨left_mem_Icc.mpr (hs.1.trans hs.2), hs⟩
    rw [← hr (hsub hq)]
    exact htr q hq
  · filter_upwards [htime] with z hz
    simp only [liftRatio, hr hz, hd hz]
  · filter_upwards [htime] with z hz
    simp only [referenceScore, hr hz, hP hz]
  · filter_upwards [htime] with z hz
    simp only [logHessian, referenceScore, hr hz, hP hz]

/-- Theorem 1 on a finite time interval, using local exponential moments
of an extension solely in the smoothing argument. -/
theorem theorem1_torus_extension_ae
    (hN : 0 < N) (ht : 0 ≤ t) (hβ : 0 < β) (hσ : β ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ Measurable (r s) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hreg : TorusLogMoments r' P' e R') (hr : EqOn r' r (Icc 0 t))
    (hPe : EqOn P' P (Icc 0 t)) (hd : EqOn R'.dt R.dt (Icc 0 t))
    (hm : Measurable (Function.uncurry r))
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ReferenceAndKernel (torusVolume d) ρ r u e P R σ s (δ s)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤
      entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
        (theorem1Constant d β E₀ D c G A) K σ σN s := by
  let S := torusLogSequence N r' e
  have hadm : ∀ n, (torusTests N e).admissible (S n) := hreg.derivatives.admissible e N
  have hp : ∀ q ∈ Icc 0 t, ∀ x, 0 < r q x := fun q hq x => hc.trans_le ((href q hq).1 x)
  have hp' : ∀ q ∈ Icc 0 t, ∀ x, 0 < r' q x := by
    intro q hq
    rw [hr hq]
    exact hp q hq
  have hlim : LogDerivativeLimits ρ r' P' e R' t := by
    obtain ⟨hi, hent⟩ := hsol.spaceTime hβ hσ hD he (fun s hs => (hP s hs).firstOrder) hdiv hdata
    intro i
    exact ⟨smoothSeq_weighted i hreg.derivatives.time_integrable hreg.time hsol.nonneg hi hent,
      fun k => smoothSeq_weighted i (hreg.derivatives.hess_integrable k) (hreg.hessian k)
        hsol.nonneg hi hent⟩
  have hcl (s : ℝ) (hs : s ∈ Icc 0 t) :
      LogTestClosure (torusVolume d) ρ r P e R ((torusTests N e).along S) s := by
    refine LogTestClosure.restrict ?_ hs hr hPe hd
    exact torus_closure_of_limits hreg.derivatives hreg.bounded hreg.gradient
      (hlim.restrict hs.2) (fun n => ⟨n, rfl⟩) rfl he hs hsol.measurable hsol.nonneg hsol.mass hp'
  have hw := hsol.weakSteps ht hadm hcl hdata
  obtain ⟨B, hb⟩ := hreg.bounded
  have hb' (q : ℝ) (hq : q ∈ Icc 0 t) (x : Cell d) : ‖Real.log (r q x)‖ ≤ B := by
    rw [← hr hq]
    exact hb (q, x)
  have hH := particleEntropy_intervalIntegrable ht hβ hσ hD he hsol.measurable hsol.nonneg
    hsol.mass hp hm.log hb' (fun s hs => (hP s hs).firstOrder) hdiv hw
  exact theorem1_of_ae_weak_testing hN ht hβ hσ hK hE hD hc hA he hsol.measurable
    hsol.nonneg hsol.mass href hsol.initial h₀ hP hH hdiv hw

end JabinWang
