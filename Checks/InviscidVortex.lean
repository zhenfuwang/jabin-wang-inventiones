import Checks.DelortVortex
import JabinWang.Theorem2Joint

/-!
# A genuine zero-diffusion particle system for the odd branch

The uniform joint density solves the equation for a singular vortex
at every particle number. Testing against a nonconstant stationary
reference gives strictly positive relative entropy. The constants
for both the upper bound and the reference are uniform in time.
-/

namespace JabinWang.Checks
open MeasureTheory Set Inviscid
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f D : Cell d → ℝ}
  {v : Fin d → Cell d → ℝ} {t : ℝ}

theorem uniform_no_diffusion (ht : 0 ≤ t)
    (h : FunctionEntropySolution (N := N) (fun _ _ => 1) 0 e F f v D 1 t) :
    FunctionEntropySolution (N := N) (fun _ _ => 1) 0 e F f v D 0 t := by
  let p := fun (_ : ℝ) (_ : Fin N → Cell d) => (1 : ℝ)
  refine ⟨h.toProbabilityData, ⟨h.equation.1, ?_⟩, h.gradient, h.measurableGradient,
    h.integrable, ?_⟩
  · intro φ hφ hc
    let μ := particleLaw (jointVolume N d) p t
    haveI : IsFiniteMeasure μ := h.toProbabilityData.spacetime_finite le_rfl
    obtain ⟨hi, he⟩ := h.equation.2 φ hφ hc
    let a := fun z : ℝ × (Fin N → Cell d) => jointLaplacian (fun x => φ (z.1, x)) z.2
    have ha : Integrable a μ := continuous_particle_integrable hφ.laplacian
    have hz : (∫ z, a z ∂μ) = 0 := by
      rw [(h.toProbabilityData.spacetime_integral (right_mem_Icc.mpr ht) ha).1]
      simp [a, fun s => integral_jointLaplacian (hφ.slice s)]
    have hid : regularParticleTest e F 0 φ = regularParticleTest e F 1 φ - a := by
      funext z
      simp only [regularParticleTest, a, Pi.sub_apply]
      ring
    simp only [hid, Pi.sub_apply]
    erw [integral_sub hi ha, hz, sub_zero]
    exact ⟨hi.sub ha, he⟩
  · filter_upwards [h.dissipation] with s hs
    unfold FunctionDissipation at *
    dsimp only at hs ⊢
    refine le_trans ?_ hs
    exact_mod_cast add_le_add_left (by simp : ENNReal.ofReal (0 : ℝ) * totalFisher p 0 s ≤
      ENNReal.ofReal (1 : ℝ) * totalFisher p 0 s) _

namespace VortexHeat
open Vortex

set_option maxHeartbeats 500000 in
theorem uniform_zero (N : ℕ) (ht : 0 < t) :
    FunctionEntropySolution (N := N) (fun _ _ => 1) 0 shearBasis 0 0 (cutoffKernel 1) 0 0 t := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hR := cutoff_correction 1
  have hk : NegSobolev K := hR.biot_mem 1
  have hd : DivergenceFreeKernel K := hR.biot_divergence 1
  have hu := uniform_solenoidal_closed N ht zero_lt_one e hk hd (zero_field e)
  have h0 : absoluteKL (jointVolume N 2) (fun _ => 1) ≠ ∞ := by
    simp [absoluteKL, densityKL]
  have hw : FunctionEntropySolution (N := N) (fun _ _ => 1) 0 e 0 0 (cutoffKernel 1) 0 1 t :=
    (biotSavart_entropy_iff (ρ := fun _ (_ : Fin N → Cell 2) => 1) (α := 1) ht zero_lt_one e hR
      (zero_field e) h0).mpr hu.toCompactEntropySolution
  exact uniform_no_diffusion ht.le hw

theorem comparison_zero :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 0 < N → ∀ t : ℝ, 0 < t →
      let p := fun (_ : ℝ) (_ : Fin N → Cell 2) => (1 : ℝ)
      FunctionEntropySolution p 0 shearBasis 0 0 (cutoffKernel 1) 0 0 t ∧
      (∀ s : ℝ, 0 < particleKL (torusVolume 2) (p s) (heatProfile 0 s)) ∧
      LinearEstimate p (heatProfile 0) M 1 0 0 t := by
  have hr := heat_reference zero_lt_one 0
  have hp (x) : 0 < heatProfile 1 0 x := lt_of_lt_of_le (by norm_num) (hr.lower 0 (by simp) x)
  obtain ⟨B, hB, _, hs⟩ := smooth_moments (hr.slice 0) hp (hr.mass 0 (by simp))
  have hv : OddVelocity (cutoffKernel 1) 1 := by simpa using cutoff_velocity 1
  refine ⟨coefficient 2 B, coefficient_pos _ hB, ?_⟩
  intro N hN t ht p
  refine ⟨uniform_zero N ht, fun s => ?_, ?_⟩
  · rw [VanishingHeat.stationary]
    exact heat_strict_kl hN zero_lt_one le_rfl
  have hm : MomentBounds (cutoffKernel 1) (heatProfile 0) 1 B t := by
    filter_upwards with q
    rw [VanishingHeat.stationary]
    exact Or.inr ⟨hv, hs⟩
  have hu := (JointSolution.of_function shearBasis_orthonormal (uniform_zero N ht)).empirical
    ht.le shearBasis_orthonormal hv.zero
  simpa only [add_zero] using theorem2_equal hN ht le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
    shearBasis_orthonormal (zero_field _) ((cutoff_correction 1).biot_integrable 1)
    zero_le_one (le_refl 0) hB (by simp) rfl (VanishingHeat.reference t) (inviscid t) hm hu

end VortexHeat
end JabinWang.Checks
