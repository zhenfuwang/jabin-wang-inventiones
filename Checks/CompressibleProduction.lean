import Checks.CompressibleEquation

/-!
# Nontrivial entropy production at equilibrium

For every particle number and time, the Fisher term in (8) equals
the opposite of the external divergence integral. Both have magnitude
at least N s π²/3. The singular pair divergence vanishes.
-/

namespace JabinWang.Checks.Compressible
open MeasureTheory Real Set
open scoped ENNReal

variable {N : ℕ} {s t : ℝ}

theorem closed (N : ℕ) (ht : 0 < t) :
    ClosedEntropySolution (particles N) (particleGradient N) shearBasis field divergence
      lineKernel 1 t := by
  have hi := interior N ht.le
  have hv : ParticleVersion (particles N) (particles N) t :=
    ⟨hi.measurable, hi.measurable, ae_eq_refl _, ae_of_all _ fun _ => ae_eq_refl _⟩
  refine (compact N ht).closed ht zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
    lineKernel_mem lineKernel_solenoidal.div_mem bounded hv hi.nonneg hi.mass ?_
  intro _ q hq
  exact ⟨_, traceFilter_neBot ht hq, le_rfl, fun _ _ _ => tendsto_const_nhds⟩

theorem external_slice (N : ℕ) (u : ℝ) :
    (∫ x, particles N u x * liftSum N (fun _ => divergence) (u, x) ∂jointVolume N 2) =
      N * ∫ x, divergence x * profile x ∂torusVolume 2 := by
  let ν := (torusVolume 2).withDensity fun x => ENNReal.ofReal (profile x)
  have hp (x) := (profile_pos x).le
  have hmp := profile_test.1.continuous.measurable
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_of_mass hp profile_mass
  have hi : Integrable divergence ν :=
    Integrable.of_bound divergence_test.1.continuous.aestronglyMeasurable (4 * π ^ 2)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (divergence_bound x))
  have he : (∫ x, divergence x ∂ν) = ∫ x, divergence x * profile x ∂torusVolume 2 := by
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hmp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul, mul_comm]
  rw [← he, ← integral_tensor_sum hi N]
  exact (integral_product_test hp hmp profile_mass (fun x => ∑ i, divergence (x i))).symm

noncomputable def source (N : ℕ) (s : ℝ) :=
  -(∫ z, liftSum N (fun _ => divergence) z ∂particleLaw (jointVolume N 2) (particles N) s)

noncomputable def fisher (N : ℕ) (s : ℝ) :=
  ∑ i, ∫ z, ‖particleGradient N i z‖ ^ 2 / particles N z.1 z.2
    ∂(volume.restrict (Ioc 0 s)).prod (jointVolume N 2)

theorem source_lower (N : ℕ) (hs : 0 ≤ s) : N * s * (π ^ 2 / 3) ≤ source N s := by
  have hi := interior N hs
  haveI := particleLaw_finite hi.measurable hi.nonneg hi.mass
  have hu := (bounded.integrable_sum (ρ := particles N) (right_mem_Icc.mpr hs)).1
  unfold source jointVolume
  rw [(particleLaw_integral hs hi.measurable hi.nonneg hu).1]
  have he := external_slice N
  unfold jointVolume at he
  simp_rw [he]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left divergence_weighted (mul_nonneg (Nat.cast_nonneg N) hs)
  linarith

theorem fisher_balance (N : ℕ) (hs : 0 ≤ s) : fisher N s = source N s := by
  have h := (moving N s).entropy_identity shearBasis_orthonormal bounded
    (tensor_equation (profile_smooth s) (profile_equation s) N) (right_mem_Icc.mpr hs)
  let p := productDensity N profile
  change logPairing (jointVolume N 2) p p + 1 * fisher N s =
    logPairing (jointVolume N 2) p p - _ at h
  rw [one_mul, sub_eq_add_neg] at h
  exact add_left_cancel h

theorem fisher_lower (N : ℕ) (hs : 0 ≤ s) : N * s * (π ^ 2 / 3) ≤ fisher N s := by
  rw [fisher_balance N hs]
  exact source_lower N hs

end JabinWang.Checks.Compressible
