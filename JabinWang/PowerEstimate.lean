import JabinWang.MaterialEstimate
import JabinWang.FirstOrderReduction

/-!
# The entropy estimate on a slab with a finite spatial power

The same particle score justifies the logarithmic tests and the
transposition of the interaction. The finite spatial power is used
for both purposes and does not contribute to the constant.
-/

namespace JabinWang.FirstOrder
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t σ σN K E₀ D c G A : ℝ}
  {drift : ((Fin N → Cell d) → ℝ) → ℝ → ℝ}

/-- A first-order coefficient for both the viscosity and the interaction. -/
noncomputable def constant (d : ℕ) (σ E₀ D c G : ℝ) : ℝ :=
  max (diffusionConstant d σ E₀ (d * (G / c)) D) (cost d σ (G / c))

theorem constant_nonneg (hσ : 0 < σ) (hE : 0 ≤ E₀) (hD : 0 ≤ D) :
    0 ≤ constant d σ E₀ D c G :=
  le_trans (by unfold diffusionConstant; positivity) (le_max_left _ _)

/-- A finite spatial power gives both the logarithmic weak tests and
the interaction estimate for every positive Fisher coefficient. -/
theorem material_evolution
    (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hc : 0 < c) (hG : 0 ≤ G) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (hpair : ∀ᵐ s ∂volume.restrict (Icc 0 t), PairMatrix (P s) K)
    (hsp : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∃ M, SpatialSobolev (r s) (P s) M)
    (hpow : HessianPower P t A)
    (hscore : ∀ᵐ s ∂volume.restrict (Icc 0 t), ScoredLaw (particleSlice ρ s) u e)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hslab : ReferenceSlab r P R t) (htime : ReferenceTimeEquation r R.dt t)
    (heq : SlabEquation r P (materialEquation P e R) e σ t)
    (hkernel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ r u e P (materialEquation P e R) s (δ s))
    (hd : StronglyMeasurable (Function.uncurry R.drift))
    (hi : LocallyIntegrable (Function.uncurry R.dt) ((volume.restrict (Icc 0 t)).prod volume))
    (henv : ∃ b, DriftEnvelope ρ R t b) :
    MaterialEvolution ρ r u e P R δ σ σN t ∧
    ∀ β : ℝ, 0 < β → ∀ᵐ s ∂volume.restrict (Icc 0 t),
      SpatialEstimate (torusVolume d) ρ r u e P β K (cost d β (G / c)) s := by
  obtain ⟨b, henv⟩ := henv
  obtain ⟨H, hH, r', P', R', p, hreg, hr', hP', hdt, hv⟩ := hslab.extendPower ht he hc
    (fun s hs => (href s hs).1) (fun s hs => (hP s hs).gradient_bound)
    hpow heq htime hd hi henv.bound
  refine ⟨material_evolution_of_extension ht hσN hD hc he href hP hdiv hsol hslab
    heq hkernel hd henv hreg hr' hP' hdt hv ?_, fun β hβ => ?_⟩
  · intro h hh htend
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol.particle] with s hs hu
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hm := fun q hq => hsol.mass q (hsub hq)
    haveI := particleLaw_finite hsol.measurable hsol.nonneg hm
    intro i
    refine hH.approximable (e := e) hh htend hs.1 hsol.measurable hsol.nonneg hm i
      ((hu i).integrable (by norm_num)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hscore] with q hq
    exact hq.joint
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hpair, hsp, hpow, hscore] with
      s hs hmat hsp' hpow' hscore'
    have h : Slice (P s) (r s) c G :=
      ⟨(hslab.continuous.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hs, mem_univ x⟩)), hc, (href s hs).1, (href s hs).2,
        (hP s hs).gradient_bound, hsp', ⟨A, hpow'⟩⟩
    intro B hB hend hi'
    exact h.spatial_bound hmat (hP s hs) hG he hN hβ hK hsol.measurable.of_uncurry_left
      (hsol.nonneg s) (hsol.mass s hs) hscore' hend hi' hB

/-- The estimate holds for every time of the continuous joint law. -/
theorem material_slab
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hG : 0 ≤ G) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (hpair : ∀ᵐ s ∂volume.restrict (Icc 0 t), PairMatrix (P s) K)
    (hsp : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∃ M, SpatialSobolev (r s) (P s) M)
    (hpow : HessianPower P t A)
    (hscore : ∀ᵐ s ∂volume.restrict (Icc 0 t), ScoredLaw (particleSlice ρ s) u e)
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
            (constant d σ E₀ (divergenceCost σ σN D) c G) K σ σN s := by
  obtain ⟨h, hred⟩ := material_evolution hN ht (hσ.trans_le hσN) hK hD hc hG he
    href hP hpair hsp hpow hscore hdiv hsol hslab htime heq hkernel hd hi henv
  exact h.estimate hN ht hσ hσN hK hE hD hc he href h₀ hP (hred σ hσ) hdiv hsol hjoint hslab

end JabinWang.FirstOrder
