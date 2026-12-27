import Checks.CompressibleProduction

/-!
# Theorem 1 with compression and a singular line interaction

This is a closed-interval test with strictly positive relative entropy,
nonzero Fisher information, unequal diffusivities, a singular interaction
and a compressible external field outside L². All constants in the
kernel norm and the external divergence norm are attained explicitly.
-/

namespace JabinWang.Checks.Compressible
open MeasureTheory Set Real
open scoped ENNReal

variable {N : ℕ} {t : ℝ}

theorem entropy_finite (hN : 0 < N) :
    particleKL (torusVolume 2) (productDensity N profile) reference ≠ ∞ := by
  have hp := ae_of_all (torusVolume 2) fun x => (profile_pos x).le
  have hr := ae_of_all (torusVolume 2) reference_pos
  rw [particleKL_tensor hN hp hr profile_mass reference_mass,
    (densityKL_formula hp hr profile_mass reference_mass).1]
  have ht : PeriodicTest (fun x => Real.log (profile x / reference x)) :=
    ⟨(profile_test.1.div reference_test.1 (fun x => (reference_pos x).ne')).log
      (fun x => (div_pos (profile_pos x) (reference_pos x)).ne'),
      fun b x => by simp only [profile_test.2 b x, reference_test.2 b x]⟩
  exact ht.integrable_mul_right profile_test.integrable

/-- The external cost is present because the two diffusivities differ. -/
theorem external_coefficient :
    divergenceCost (1 / 2) 1 (divergenceSize divergence) = 4 * π ^ 2 := by
  rw [divergence_size]
  norm_num [divergenceCost]

theorem theorem1 (hN : 0 < N) (ht : 0 < t) :
    let p := particles N
    let r := fun _ : ℝ => reference
    let U := FirstOrder.extendedUpper p r lineKernel divergence t (1 / 2) 1 (2 / 9)
    ¬ MemLp field 2 (torusVolume 2) ∧ divergenceSize divergence = 4 * π ^ 2 ∧
    kernelNorm lineKernel = 1 / 2 ∧
    CompactFluxEquation lineKernel field r shearBasis (1 / 2) t ∧
    ClosedEntropySolution p (particleGradient N) shearBasis field divergence lineKernel 1 t ∧
    ClosedEstimate p r (particleGradient N) shearBasis field divergence lineKernel t (1 / 2) 1 (2 / 9) ∧
    ∀ s ∈ Icc 0 t,
      N * s * (π ^ 2 / 3) ≤ fisher N s ∧ fisher N s = source N s ∧
      ENNReal.ofReal (49 / 2592) ≤ particleKL (torusVolume 2) (p s) (r s) ∧
      particleKL (torusVolume 2) (p s) (r s) ≤ U s ∧ U s < ∞ := by
  intro p r U
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hk := lineKernel_mem
  have hd := lineKernel_solenoidal.div_mem
  have hr := reference_smooth t
  have heq := hr.compactFlux ht hk hd shearBasis_orthonormal bounded (reference_equation t)
  have hw := compact N ht
  have hu := theorem1_compact hN ht (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
    (by norm_num : (0 : ℝ) < 2 / 9) e hk hd bounded (hr.regularity ht.le) heq ⟨_, hw⟩
  have hb := hu.continuous ht hr.smooth.continuous.continuousOn ((moving N t).trace)
  refine ⟨not_memLp, divergence_size, lineKernel_norm, heq, closed N ht,
    hu.closed hN ht zero_lt_one e hk hd bounded hw, fun s hs =>
    ⟨fisher_lower N hs.1, fisher_balance N hs.1, positive_entropy hN, hb s hs, ?_⟩⟩
  dsimp only [U, FirstOrder.extendedUpper]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨(entropy_finite hN).lt_top, ENNReal.div_lt_top ENNReal.one_ne_top
      (by exact_mod_cast hN.ne')⟩, ENNReal.ofReal_lt_top⟩)

end JabinWang.Checks.Compressible
