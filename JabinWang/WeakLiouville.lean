import JabinWang.IntegratedInteraction
import JabinWang.WeakLaplacian

/-!
# The weak Liouville step of Theorem 1

The input is the weak equation on an admissible class, approximation
of the log product, and distributional pairings against the density.
The integrated log identity, the Laplacian identity and the reduction
of the signed interaction are derived below.
-/

namespace JabinWang
open MeasureTheory Set InteractionFields
open scoped RealInnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N d : ℕ} {ν : Measure X} {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ}
  {e : Fin d → E} {P : ℝ → InteractionFields X d} {R : ReferenceEquation X E}
  {u : Fin N → ℝ × (Fin N → X) → E} {s σ σN D K G δ : ℝ} {T : LiouvilleTests X E N d}

/-- The time component of a sample from the space-time law lies in the
integration interval, even for a density that vanishes on a large set. -/
theorem particleLaw_time {Y : Type*} [MeasurableSpace Y] (m : Measure Y) [SigmaFinite m]
    (p : ℝ → Y → ℝ) (s : ℝ) : ∀ᵐ z ∂particleLaw m p s, z.1 ∈ Icc 0 s := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx)

/-- Weak data at one endpoint. The scalar `δ` includes the empirical
average but no entropy normalization. The divergence pairings describe
limits of actions on test gradients. -/
structure WeakLiouvilleStep (ν : Measure X) (ρ : ℝ → (Fin N → X) → ℝ) (r : ℝ → X → ℝ)
    (u : Fin N → ℝ × (Fin N → X) → E) (e : Fin d → E) (P : ℝ → InteractionFields X d)
    (R : ReferenceEquation X E) (T : LiouvilleTests X E N d) (σ σN s δ : ℝ) : Prop where
  entropy : Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => ν)
  particle : ∀ i, MemLp (u i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  empirical : ∀ i, MemLp (empiricalPotential e P i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  mean : ∀ i, MemLp (meanPotential ν r P e i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  drift : ∀ i, MemLp (R.lift i) 2 (particleLaw (Measure.pi fun _ => ν) ρ s)
  matrix : ∀ i k, AEStronglyMeasurable (matrixFluctuation ν r P i k)
    (particleLaw (Measure.pi fun _ => ν) ρ s)
  external : Integrable (liftSum N R.divF) (particleLaw (Measure.pi fun _ => ν) ρ s)
  convolution : Integrable (liftSum N R.divMean) (particleLaw (Measure.pi fun _ => ν) ρ s)
  trace : ∀ᵐ z ∂particleLaw (Measure.pi fun _ => ν) ρ s, ∀ i : Fin N,
    R.lap z.1 (z.2 i) = ∑ k : Fin d, (P z.1).hess (finProdFinEquiv (k, k)) (z.2 i)
  reference : ∀ᵐ z ∂particleLaw (Measure.pi fun _ => ν) ρ s, ∀ i : Fin N,
    R.dt z.1 (z.2 i) + r z.1 (z.2 i) * ⟪R.drift z.1 (z.2 i), referenceScore e r P i z⟫ +
      r z.1 (z.2 i) * (R.divF z.1 (z.2 i) + R.divMean z.1 (z.2 i)) = σ * R.lap z.1 (z.2 i)
  weak : WeakTesting (Measure.pi fun _ => ν) ρ u σN s T.admissible
    (liouvilleDrift (particleLaw (Measure.pi fun _ => ν) ρ s) ν r P e u R T)
  closure : LogTestClosure ν ρ r P e R T s
  empirical_div : DensityDivergencePairing (Measure.pi fun _ => ν) ρ s u (empiricalPotential e P) δ
  mean_div : DensityDivergencePairing (Measure.pi fun _ => ν) ρ s u (meanPotential ν r P e)
    (∫ z, liftSum N R.divMean z ∂particleLaw (Measure.pi fun _ => ν) ρ s)
  gradient : WeakGradientTesting (particleLaw (Measure.pi fun _ => ν) ρ s) u T
  dissipation : logPairing (Measure.pi fun _ => ν) (ρ s) (ρ s) +
    σN * scoreEnergy (particleLaw (Measure.pi fun _ => ν) ρ s) u ≤
      logPairing (Measure.pi fun _ => ν) (ρ 0) (ρ 0) -
        (∫ z, liftSum N R.divF z ∂particleLaw (Measure.pi fun _ => ν) ρ s) - δ

/-- Recover the unnormalized double sums of (29) from the weak data. -/
noncomputable def weakIntegralsAt (ν : Measure X) (ρ : ℝ → (Fin N → X) → ℝ) (r : ℝ → X → ℝ)
    (u : Fin N → ℝ × (Fin N → X) → E) (e : Fin d → E) (P : ℝ → InteractionFields X d)
    (R : ReferenceEquation X E) (s δ : ℝ) : WeakIntegrals :=
  let μ := particleLaw (Measure.pi fun _ => ν) ρ s
  ⟨∫ z, liftSum N R.divF z ∂μ, N * δ, N * ∫ z, liftSum N R.divMean z ∂μ,
    N * forceCorrection μ ν r P e u, ∫ z, liftRatio N r R.lap z ∂μ⟩

variable [IsProbabilityMeasure ν]

/-- Integrate the pointwise external divergence bound against the unit mass flow. -/
theorem external_divergence_le {F : ℝ → X → ℝ}
    (hs : 0 ≤ s) (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 s, (∫ x, ρ q x ∂(Measure.pi fun _ => ν)) = 1)
    (hF : ∀ q ∈ Icc 0 s, ∀ x, |F q x| ≤ D)
    (hi : Integrable (liftSum N F) (particleLaw (Measure.pi fun _ => ν) ρ s)) :
    -(∫ z, liftSum N F z ∂particleLaw (Measure.pi fun _ => ν) ρ s) ≤ N * s * D := by
  obtain ⟨he, hj⟩ := particleLaw_integral hs hm hp hi
  rw [he, ← intervalIntegral.integral_neg]
  refine (intervalIntegral.integral_mono_on hs hj.neg
    (intervalIntegrable_const (c := N * D)) ?_).trans_eq ?_
  · intro q hq
    simp only [Pi.neg_apply]
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    have hb (x : Fin N → X) : |liftSum N F (q, x)| ≤ N * D := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => hF q hq (x i)).trans_eq (by simp))
    have hρ := integrable_of_integral_eq_one (hmass q hq)
    refine (norm_integral_le_of_norm_le (hρ.mul_const (N * D)) ?_).trans_eq ?_
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp q x)]
      exact mul_le_mul_of_nonneg_left (hb x) (hp q x)
    · rw [integral_mul_const, hmass q hq, one_mul]
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring

/-- Pass from uniform bounds on the primitive matrix to the essential
bounds needed for the limit of the weak tests. -/
theorem WeakLiouvilleStep.bounded_matrix
    (h : WeakLiouvilleStep ν ρ r u e P R T σ σN s δ) (hK : 0 ≤ K)
    (hr : ∀ q ∈ Icc 0 s, (∀ x, 0 < r q x) ∧ Measurable (r q) ∧ (∫ x, r q x ∂ν) = 1)
    (hP : ∀ q ∈ Icc 0 s, (P q).FirstOrderBounds K G) (i : Fin N) (k : Fin (d * d)) :
    MemLp (matrixFluctuation ν r P i k) ∞ (particleLaw (Measure.pi fun _ => ν) ρ s) := by
  refine memLp_top_of_bound (h.matrix i k) (2 * K) ?_
  filter_upwards [particleLaw_time (Measure.pi fun _ => ν) ρ s] with z hz
  obtain ⟨hrp, _, hr1⟩ := hr z.1 hz
  haveI : IsProbabilityMeasure (referenceLaw ν r z.1) :=
    isProbabilityMeasure_withDensity_of_mass (fun x => (hrp x).le) hr1
  rw [Real.norm_eq_abs]
  exact matrixFluctuation_bound hK (hP z.1 hz).matrix_meas (hP z.1 hz).matrix_bound i k z.2

/-- Identify the transport of the reference field with its score pairing. -/
theorem ReferenceEquation.transport_eq {μ : Measure (ℝ × (Fin N → X))}
    {v : Fin N → ℝ × (Fin N → X) → E}
    (hb : ∀ i, MemLp (R.lift i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ) :
    Integrable (meanTransport R.drift v) μ ∧
    (∫ z, meanTransport R.drift v z ∂μ) = scoreCross μ R.lift v := by
  have hi (i : Fin N) (_ : i ∈ Finset.univ) := integrable_score_inner (hb i) (hv i)
  exact ⟨integrable_finset_sum Finset.univ hi, integral_finset_sum Finset.univ hi⟩

/-- From the weak formulation of (6) and the one-particle equation to
all four identities used by the preceding field estimate. -/
theorem WeakLiouvilleStep.toWeakFieldStep
    (h : WeakLiouvilleStep ν ρ r u e P R T σ σN s δ)
    (hN : 0 < N) (hs : 0 ≤ s) (he : Orthonormal ℝ e) (hK : 0 ≤ K)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 s, (∫ x, ρ q x ∂(Measure.pi fun _ => ν)) = 1)
    (hr : ∀ q ∈ Icc 0 s, (∀ x, 0 < r q x) ∧ Measurable (r q) ∧ (∫ x, r q x ∂ν) = 1)
    (hP : ∀ q ∈ Icc 0 s, (P q).FirstOrderBounds K G)
    (hD : ∀ q ∈ Icc 0 s, ∀ x, |R.divF q x| ≤ D) :
    WeakFieldStep (Measure.pi fun _ => ν) ρ (fun q => productDensity N (r q))
      u (referenceScore e r P) (empiricalPotential e P) (reducedInteraction ν ρ r u e P)
      σ σN s D (weakIntegralsAt ν ρ r u e P R s δ) ∧
    IntervalIntegrable (reducedInteraction ν ρ r u e P) volume 0 s := by
  let m := Measure.pi (fun _ : Fin N => ν)
  let μ := particleLaw m ρ s
  have hV := h.bounded_matrix hK hr hP
  have hc (i : Fin N) : MemLp (vectorCorrection ν r P e i) 2 μ :=
    (h.empirical i).sub (h.mean i)
  obtain ⟨htest, hdt, hv, hH⟩ := h.closure.test he h.particle h.drift hc hV h.weak
  have hpos : ∀ᵐ z ∂μ, ∀ i : Fin N, 0 < r z.1 (z.2 i) :=
    (particleLaw_time m ρ s).mono fun z hz i => (hr z.1 hz).1 (z.2 i)
  obtain ⟨htrans, heq⟩ := ReferenceEquation.transport_eq h.drift hv
  obtain ⟨hlap, hparts⟩ := h.closure.laplacian h.particle h.gradient h.trace
  have hlog := integral_log_product_transport hpos h.reference hdt htrans hlap
    h.external h.convolution
  rw [heq] at hlog
  obtain ⟨hforce, hi⟩ := integrated_interaction hs he hm hp hr h.particle hv
    h.empirical h.mean hV hH h.empirical_div h.mean_div
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  refine ⟨⟨?_, h.particle, hv, h.empirical, external_divergence_le hs hm hp hmass hD h.external,
    ?_, ?_, ?_, ?_, ?_⟩, hi⟩
  · have hpositive (x : Fin N → X) : 0 < productDensity N (r s) x :=
      Finset.prod_pos fun i _ => (hr s (right_mem_Icc.mpr hs)).1 (x i)
    obtain ⟨_, _, htr, _⟩ := h.closure
    exact ⟨ae_of_all _ (hp s), ae_of_all _ fun x => (hpositive x).le,
      ae_of_all _ fun x hx => ((hpositive x).ne' hx).elim, h.entropy,
      memLp_one_iff_integrable.mp (htr s (by simp)).limit⟩
  · simp only [weakIntegralsAt, mul_div_cancel_left₀ _ hn]
    exact h.empirical_div.score hm hp
  · simp only [weakIntegralsAt, mul_div_cancel_left₀ _ hn]
    exact h.dissipation
  · simp only [weakIntegralsAt, mul_div_cancel_left₀ _ hn]
    linarith only [htest, hlog]
  · exact hparts
  · rw [← hforce]
    simp only [weakIntegralsAt]
    field_simp

end JabinWang
