import JabinWang.Theorem1Slab
import JabinWang.DriftMarginal
import JabinWang.MaterialRegularity
import JabinWang.MaterialClosure

/-!
# The entropy bound with material derivatives

Apply the entropy inequality at good endpoints, then select the
continuous joint traces using the original distributional equation.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t σ σN K E₀ D c G A : ℝ}
  {drift : ((Fin N → Cell d) → ℝ) → ℝ → ℝ}

/-- The weak logarithmic tests, before any choice of how much diffusion
to spend on the interaction or on the viscosity error. -/
structure MaterialEvolution (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (u : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (P : ℝ → InteractionFields (Cell d) d) (R : ReferenceEquation (Cell d) E)
    (δ : ℝ → ℝ) (σ σN t : ℝ) : Prop where
  steps : ∃ T, ∀ᵐ s ∂volume.restrict (Icc 0 t),
    WeakLiouvilleStep (torusVolume d) ρ r u e P (materialEquation P e R) T σ σN s (δ s)
  integrable : IntervalIntegrable (fun s => particleEntropy (torusVolume d) (ρ s) (r s)) volume 0 t
  entropy : UniformParticleEntropy ρ t
  logBound : ∃ M, ∀ s ∈ Icc 0 t, ∀ x, ‖Real.log (r s x)‖ ≤ M

/-- Construct the common weak evolution for both diffusion estimates.
Only positivity of the particle diffusion is needed here. -/
theorem material_evolution_of_extension
    (ht : 0 < t) (hσN : 0 < σN) (hD : 0 ≤ D) (hc : 0 < c) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hslab : ReferenceSlab r P R t)
    (heq : SlabEquation r P (materialEquation P e R) e σ t)
    (hkernel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ r u e P (materialEquation P e R) s (δ s))
    (hd : StronglyMeasurable (Function.uncurry R.drift))
    {b : Cell d → ℝ} (henv : DriftEnvelope ρ R t b)
    {L : DerivativeClass d} {r' : ℝ → Cell d → ℝ}
    {P' : ℝ → InteractionFields (Cell d) d} {R' : ReferenceEquation (Cell d) E}
    {p : ℝ × Cell d → ℝ}
    (hreg : MaterialLog r' P' e R' p (fun x => (∑ _ : Fin d, b x * G) / c) L)
    (hr' : EqOn r' r (Icc 0 t)) (hP' : EqOn P' P (Icc 0 t))
    (hdt : EqOn R'.dt R.dt (Icc 0 t)) (hv : R'.drift = R.drift)
    (happ : ∀ h : ℕ → ℝ, (∀ n, h n ∈ Ioc 0 1) → Tendsto h atTop (𝓝 0) →
      ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N, L.Approximable
        ((particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i)) h) :
    MaterialEvolution ρ r u e P R δ σ σN t := by
  have hr (s : ℝ) (hs : s ∈ Icc 0 t) (x : Cell d) := hc.trans_le ((href s hs).1 x)
  have hdata := heq.data hr hkernel
  let h := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hh (n : ℕ) : h n ∈ Ioc 0 1 :=
    ⟨by unfold h; positivity, div_le_self zero_le_one (by simp)⟩
  have htend : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let S := averagedTests r' e h
  have hadm : ∀ n m, (torusTests N e).admissible ((S n m).lift N) :=
    fun n => (hreg.averaged (hh n).1).admissible e N
  obtain ⟨hiρ, hiE⟩ := hsol.spaceTime (R := materialEquation P e R) hσN le_rfl hD he hP hdiv hdata
  have hpos : ∀ q ∈ Icc 0 t, ∀ x, 0 < r' q x := by
    intro q hq
    rw [hr' hq]
    exact hr q hq
  have hmat : EqOn (materialEquation P' e R').dt (materialEquation P e R).dt (Icc 0 t) := by
    intro q hq
    funext x
    simp only [materialEquation, hdt hq, hP' hq, hv]
  have hweak : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      WeakLiouvilleStep (torusVolume d) ρ r u e P (materialEquation P e R)
        (materialTests N e R S) σ σN s (δ s) := by
    apply hsol.material_steps ht.le S hadm hdata
    filter_upwards [ae_restrict_mem measurableSet_Icc, henv.marginals hd G c,
      happ h hh htend] with s hs hm ha
    have hcl := hreg.closure_of_approximation hh htend he hs hsol.measurable hsol.nonneg hsol.mass hpos
      (integrable_shrink_time hiρ hs.2) (integrable_shrink_time hiE hs.2) ha (by rw [hv]; exact hm)
    have hc' := hcl.1.restrict (R := materialEquation P e R) hs hr' hP' hmat
    have ha := hcl.2
    unfold materialTests materialTest at hc'
    unfold ReferenceEquation.lift at ha
    rw [hv] at hc' ha
    exact ⟨hc', ha⟩
  have hent := hsol.uniformParticleEntropy (R := materialEquation P e R) hσN le_rfl hD he hP hdiv hdata
  obtain ⟨M, hM⟩ := hreg.bounded
  have hb (s) (hs : s ∈ Icc 0 t) (x : Cell d) : ‖Real.log (r s x)‖ ≤ M := by
    rw [← hr' hs]
    exact hM (s, x)
  have hH := particleEntropy_intervalIntegrable (R := materialEquation P e R)
    ht.le hσN le_rfl hD he hsol.measurable hsol.nonneg hsol.mass hr hslab.measurable.log
    hb hP hdiv hweak
  exact ⟨⟨_, hweak⟩, hH, hent, M, hb⟩

/-- The estimate with a linear viscosity error from the weak evolution. -/
theorem MaterialEvolution.estimate {J : ℝ}
    (h : MaterialEvolution ρ r u e P R δ σ σN t)
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (hred : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      SpatialEstimate (torusVolume d) ρ r u e P σ K J s)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hjoint : JointLiouvilleEquation ρ drift σN t)
    (hslab : ReferenceSlab r P R t) :
    ∃ q, JointLimit ρ q t ∧ JointLiouvilleEquation q drift σN t ∧
      JointTraceContinuous q t ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
      LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (r s)) (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, Integrable (fun x => q s x * Real.log (q s x / productDensity N (r s) x))
        (Measure.pi fun _ => torusVolume d) ∧ particleEntropy (torusVolume d) (q s) (r s) ≤
          entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
            (max (diffusionConstant d σ E₀ (d * (G / c)) (divergenceCost σ σN D)) J) K σ σN s := by
  have hr (s : ℝ) (hs : s ∈ Icc 0 t) (x : Cell d) := hc.trans_le ((href s hs).1 x)
  obtain ⟨T, hweak⟩ := h.steps
  have hw := hjoint.balance ht hsol.measurable hsol.nonneg hsol.mass
  have hlog : ContinuousOn (fun z : ℝ × Cell d => Real.log (r z.1 z.2)) (Icc 0 t ×ˢ univ) :=
    hslab.continuous.log (fun z hz => (hr z.1 hz.1 z.2).ne')
  have hae := theorem1_ae_of_reduction (R := materialEquation P e R)
    hN ht.le hσ hσN hK hE hD hc he hsol.measurable hsol.nonneg hsol.mass
    (fun s hs => ⟨(href s hs).1, hslab.measurable.of_uncurry_left, (href s hs).2⟩)
    hsol.initial h₀ hP hred h.integrable hdiv hweak (divergenceCost_nonneg (σ := σ) (σN := σN) hD)
    (by by_cases heq : σ = σN <;> simp [divergenceCost, heq])
  obtain ⟨q, hq, hinit, hagree, hlsc, hbound⟩ :=
    hw.representative_bound hN ht hsol.measurable hsol.nonneg hsol.mass h.entropy
      (fun s hs => ⟨hr s hs, hslab.measurable.of_uncurry_left, (href s hs).2⟩)
      hlog h.logBound (by unfold entropyUpperBound; fun_prop) hae
  exact ⟨q, hq, hjoint.congr ht.le hinit hagree, hq.jointTraceContinuous ht,
    hinit, hagree, hlsc, hbound⟩

/-- Both a finite power and exponential moments can justify the same
logarithmic tests. The time evolution needs only the approximation
of the chosen class and an instantaneous interaction estimate. -/
theorem theorem1_material_of_extension {J : ℝ}
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (hred : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      SpatialEstimate (torusVolume d) ρ r u e P σ K J s)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hjoint : JointLiouvilleEquation ρ drift σN t)
    (hslab : ReferenceSlab r P R t)
    (heq : SlabEquation r P (materialEquation P e R) e σ t)
    (hkernel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ r u e P (materialEquation P e R) s (δ s))
    (hd : StronglyMeasurable (Function.uncurry R.drift))
    {b : Cell d → ℝ} (henv : DriftEnvelope ρ R t b)
    {L : DerivativeClass d} {r' : ℝ → Cell d → ℝ}
    {P' : ℝ → InteractionFields (Cell d) d} {R' : ReferenceEquation (Cell d) E}
    {p : ℝ × Cell d → ℝ}
    (hreg : MaterialLog r' P' e R' p (fun x => (∑ _ : Fin d, b x * G) / c) L)
    (hr' : EqOn r' r (Icc 0 t)) (hP' : EqOn P' P (Icc 0 t))
    (hdt : EqOn R'.dt R.dt (Icc 0 t)) (hv : R'.drift = R.drift)
    (happ : ∀ h : ℕ → ℝ, (∀ n, h n ∈ Ioc 0 1) → Tendsto h atTop (𝓝 0) →
      ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N, L.Approximable
        ((particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i)) h) :
    ∃ q, JointLimit ρ q t ∧ JointLiouvilleEquation q drift σN t ∧
      JointTraceContinuous q t ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
      LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (r s)) (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, Integrable (fun x => q s x * Real.log (q s x / productDensity N (r s) x))
        (Measure.pi fun _ => torusVolume d) ∧ particleEntropy (torusVolume d) (q s) (r s) ≤
          entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
            (max (diffusionConstant d σ E₀ (d * (G / c)) (divergenceCost σ σN D)) J) K σ σN s := by
  have h := material_evolution_of_extension ht (hσ.trans_le hσN) hD hc he href hP hdiv
    hsol hslab heq hkernel hd henv hreg hr' hP' hdt hv happ
  exact h.estimate hN ht hσ hσN hK hE hD hc he href h₀ hP hred hdiv hsol hjoint hslab

/-- The bound on a nondegenerate closed time interval. The reference
extension and the continuous representative are constructed in the proof. -/
theorem theorem1_material_slab
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hjoint : JointLiouvilleEquation ρ drift σN t)
    (hslab : ReferenceSlab r P R t) (htime : ReferenceTimeEquation r R.dt t)
    (heq : SlabEquation r P (materialEquation P e R) e σ t)
    (hkernel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ r u e P (materialEquation P e R) s (δ s))
    (hd : StronglyMeasurable (Function.uncurry R.drift))
    (hi : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume))
    (henv : ∃ b, DriftEnvelope ρ R t b) :
    ∃ q, JointLimit ρ q t ∧ JointLiouvilleEquation q drift σN t ∧
      JointTraceContinuous q t ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
      LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (r s)) (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, Integrable (fun x => q s x * Real.log (q s x / productDensity N (r s) x))
        (Measure.pi fun _ => torusVolume d) ∧ particleEntropy (torusVolume d) (q s) (r s) ≤
          entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
            (theorem1Constant d σ E₀ (divergenceCost σ σN D) c G A) K σ σN s := by
  have hr (s : ℝ) (hs : s ∈ Icc 0 t) (x : Cell d) := hc.trans_le ((href s hs).1 x)
  have hdata := heq.data hr hkernel
  obtain ⟨b, henv⟩ := henv
  obtain ⟨r', P', R', p, hreg, hr', hP', hdt, hv⟩ := hslab.extendMaterial ht he hc
    (fun s hs => (href s hs).1) (fun s hs => (hP s hs).gradient_bound)
    hA (fun s hs => (hP s hs).growth) heq htime hd hi henv.bound
  refine theorem1_material_of_extension
    (J := interactionConstant d σ (G / c) (max 1 (1 / c) * A)) hN ht hσ hσN hK hE hD hc he
    href h₀ (fun s hs => (hP s hs).firstOrder) ?_ hdiv hsol hjoint hslab heq hkernel hd henv
    hreg hr' hP' hdt hv ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact spatialEstimate_of_bounds hN he hσ hK hA hc (href s hs).1
      hslab.measurable.of_uncurry_left (href s hs).2 (hP s hs) (hsol.mass s hs)
  · intro h hh htend
    obtain ⟨hiρ, hiE⟩ := hsol.spaceTime (R := materialEquation P e R)
      hσ hσN hD he (fun s hs => (hP s hs).firstOrder) hdiv hdata
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact fun i => exponentialClass_approximable hh htend i hsol.nonneg
      (integrable_shrink_time hiρ hs.2) (integrable_shrink_time hiE hs.2)

end JabinWang
