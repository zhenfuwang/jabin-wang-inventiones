import Checks.FirstOrder

/-!
# Theorem 1 with an unbounded shear and a uniform reference

The reference equation holds even when the interaction kernel has
nonzero divergence. This example constructs the one-particle data and
treats both a joint space-time entropy solution and the earlier
centered formulation of the particle equation.
-/

namespace JabinWang.Examples
open MeasureTheory Set Checks
open scoped ENNReal

private theorem uniform_slice {d : ℕ} :
    SpatialSobolev (fun _ : Cell d => 1) ⟨0, 0, 0, 0⟩ 1 := by
  have ho : CellLp (fun _ : Cell d => 1) 1 := by
    refine ⟨measurable_const, fun _ _ => rfl, memLp_const _, ?_⟩
    rw [eLpNorm_const' _ (by simp) (by simp)]
    simp
  have hz : CellLp (fun _ : Cell d => 0) 1 :=
    ⟨measurable_const, fun _ _ => rfl, memLp_const _, by simp⟩
  refine ⟨ho, fun _ => hz, fun _ => hz, ?_, by simp [WeakPartial]⟩
  intro j
  apply (torusPartial_iff ho hz).mp
  intro ψ hψ
  simp [hψ.integral_partial j]

theorem uniform_data (d : ℕ) (t : ℝ) :
    TorusReferenceData (fun _ (_ : Cell d) => 1) t 1 ∧
    densityHessianSize (fun _ (_ : Cell d) => 1) t = 0 := by
  refine ⟨⟨measurable_const, fun _ _ => rfl, by simp, ae_of_all _ fun _ => ae_of_all _ fun _ =>
    le_rfl, 1, zero_le_one, ae_of_all _ fun _ =>
      torusSobolev_iff.mpr ⟨_, uniform_slice⟩⟩, ?_⟩
  let r := fun (_ : ℝ) (_ : Cell d) => (1 : ℝ)
  let D := kernelFields 0 0 (canonicalGrad r) (canonicalHess r)
  have hs : HessianSlope D t 0 := by
    intro p _
    filter_upwards with s k
    have he : (D s).hess k =ᵐ[torusVolume d] 0 :=
      ae_restrict_of_ae (uniform_slice.canonicalHess_eq (r := r) (s := s) k)
    rw [eLpNorm_congr_ae he]
    exact ⟨(memLp_congr_ae he).mpr MemLp.zero', by simp⟩
  exact le_bot_iff.mp (by simpa using hs.size_le le_rfl)

variable {N : ℕ} {κ : KernelDistribution 2} {t σ σN : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

private theorem uniform_estimate (ht : 0 < t)
    (hz : densityHessianSize (fun _ (_ : Cell 2) => 1) t = 0)
    (h : Theorem1Estimate ρ (fun _ _ => 1) κ 0 t σ σN 1) :
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let P := kernelFields 0 0 (canonicalGrad r) (canonicalHess r)
    let E₀ := normalizedEntropy N (Measure.pi fun _ => torusVolume 2) (ρ 0)
    let G := sobolevGradientBound 2 (referenceSize r P t 0)
    let C := 16 * theorem1Constant 2 σ E₀ 0 1 G 0
    ∃ q, JointLimit ρ q t ∧ ∀ s ∈ Icc 0 t,
      particleEntropy (torusVolume 2) (q s) (fun _ => 1) ≤
        entropyUpperBound N (particleEntropy (torusVolume 2) (ρ 0) (fun _ => 1))
          C (kernelNorm κ) σ σN s := by
  intro r P E₀ G C
  obtain ⟨_, v, q, hv, hq, _, _, ha, _, hb⟩ := h
  have hv' (x : Cell 2) : EqOn (fun s => v s x) (fun _ => (1 : ℝ)) (Icc 0 t) := by
    have hc : ContinuousOn (fun s => v s x) (Icc 0 t) :=
      hv.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, trivial⟩)
    refine Measure.eqOn_Icc_of_ae_eq volume ht.ne ?_ hc continuousOn_const
    filter_upwards [ha, ae_restrict_mem measurableSet_Icc] with s hs hst
    have hc' : Continuous (v s) := hv.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hst, trivial⟩)
    exact congrFun ((Continuous.ae_eq_iff_eq volume hc' continuous_const).mp hs.1) x
  refine ⟨q, hq, fun s hs => ?_⟩
  have he : v s = fun _ => (1 : ℝ) := funext fun x => hv' x hs
  have hD : divergenceCost σ σN (divergenceSize (0 : Cell 2 → ℝ)) = 0 := by
    simp [divergenceCost, divergenceSize]
  simpa only [he, hD, hz, ENNReal.toReal_zero, mul_zero] using (hb s hs).2.2.2

/-- Theorem 1 for a shear with infinite second moment. The particle
hypothesis involves only the external field, the kernel and its divergence. -/
theorem theorem1_shear_joint (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN)
    (hκ : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hsol : SpaceTimeEntropySolution ρ w shearBasis (shearField singularProfile) 0 κ σN t) :
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let E₀ := normalizedEntropy N (Measure.pi fun _ => torusVolume 2) (ρ 0)
    let C := 16 * FirstOrder.constant 2 σ E₀ 0 1 (FirstOrder.size r t)
    ∃ q, JointLimit ρ q t ∧ ∀ s ∈ Icc 0 t,
      particleEntropy (torusVolume 2) (q s) (fun _ => 1) ≤
        entropyUpperBound N (particleEntropy (torusVolume 2) (ρ 0) (fun _ => 1))
          C (kernelNorm κ) σ σN s := by
  have hr := uniform_reference 2 t
  have hF := (singularShear_current N).1
  have heq := (torusFlux_iff_spaceTime ht (hr.data (referenceExponent_mem 2)).1
    hκ hd shearBasis_orthonormal hF).mp
    (singularShear_torusFlux hκ σ t).1
  have h := theorem1 hN ht hσ hσN zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
    hκ hd hF hr heq hsol
  obtain ⟨q, hq, _, hb⟩ := h.continuous_reference ht continuousOn_const
  refine ⟨q, hq, fun s hs => ?_⟩
  have hD : divergenceCost σ σN (divergenceSize (0 : Cell 2 → ℝ)) = 0 := by
    simp [divergenceCost, divergenceSize]
  simpa only [FirstOrder.upper, FirstOrder.coefficient, hD] using (hb s hs).2

/-- The same uniform density is used at every time, including the
terminal time. The only remaining solution hypothesis concerns (6) and (8). -/
theorem theorem1_shear (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN)
    (hκ : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) :
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let F := shearField singularProfile
    let W := kernelMatrix hκ hd
    let U := kernelVector hκ hd
    let P := kernelFields W U (canonicalGrad r) (canonicalHess r)
    let a := splitSource W U F 0 r P shearBasis σ
    let R := singularReference F 0 (divergenceSize (0 : Cell 2 → ℝ)) W U r a P shearBasis
    DistributionalEntropySolution ρ r w shearBasis P R σN t →
    let E₀ := normalizedEntropy N (Measure.pi fun _ => torusVolume 2) (ρ 0)
    let G := sobolevGradientBound 2 (referenceSize r P t 0)
    let C := 16 * theorem1Constant 2 σ E₀ 0 1 G 0
    ∃ q, JointLimit ρ q t ∧ ∀ s ∈ Icc 0 t,
      particleEntropy (torusVolume 2) (q s) (fun _ => 1) ≤
        entropyUpperBound N (particleEntropy (torusVolume 2) (ρ 0) (fun _ => 1))
          C (kernelNorm κ) σ σN s := by
  intro r F W U P a R hsol E₀ G C
  obtain ⟨hr, hz⟩ := uniform_data 2 t
  have hF := (singularShear_current N).1
  have heq := (torusFlux_iff_spaceTime ht hr hκ hd shearBasis_orthonormal hF).mp
    (singularShear_torusFlux hκ σ t).1
  exact uniform_estimate ht hz
    (theorem1_spaceTime hN ht hσ hσN zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
      hκ hd hF hr (by simp [hz]) heq hsol)

/-- For the singular shear, uniform initial laws, equal diffusion
coefficients and zero interaction, the bound supplied by Theorem 1
reduces to the finite-size term. All solution data are constructed. -/
theorem theorem1_shear_uniform (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) :
    ∃ q, JointLimit (N := N) (d := 2) (fun _ _ => 1) q t ∧
      ∀ s ∈ Icc 0 t, particleEntropy (torusVolume 2) (q s) (fun _ => 1) ≤ 1 / N := by
  have hκ : NegSobolev (0 : KernelDistribution 2) := ⟨0, zero_size (Fin 2)⟩
  have hd : NegSobolev (kernelDiv (0 : KernelDistribution 2)) := by
    have he : kernelDiv (0 : KernelDistribution 2) = 0 := by
      funext i φ
      simp [kernelDiv]
    rw [he]
    exact ⟨0, zero_size Unit⟩
  obtain ⟨q, hq, h⟩ := theorem1_shear_joint hN ht hσ le_rfl hκ hd
    (singularShear_solution N ht.le σ)
  refine ⟨q, hq, fun s hs => ?_⟩
  have hz := (zero_kernel_split (d := 2)).1
  simpa [entropyUpperBound, hz, particleEntropy, normalizedRelativeEntropy, productDensity]
    using h s hs

end JabinWang.Examples
