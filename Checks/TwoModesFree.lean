import Checks.TwoModesScale
import JabinWang.Theorem1W1NoninteractingLimit
import JabinWang.TensorObservation

/-!
# Removing the finite particle error for the two heat modes
-/

namespace JabinWang
namespace Checks.TwoModes
open MeasureTheory Real Set Filter
open Lacunary hiding reference
open scoped ENNReal Topology RealInnerProductSpace

variable {T s t a b : ℝ} {N k n : ℕ} {ψ : Cell 2 → ℝ}
  {ρ η : ℝ → (Fin k → Cell 2) → ℝ}
  {v u : Fin k → ℝ × (Fin k → Cell 2) → EuclideanSpace ℝ (Fin 2)}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}


/-- The interaction is tangent to this product law at every time.
Thus the same density also solves the equation with zero interaction. -/
theorem solution_zero (hT : 0 < T) (ha : 0 ≤ a) (hb : a ≤ 1) (N : ℕ) :
    EntropySolution (particles a T N) shearBasis (shearField singularProfile) 0 0 1 T := by
  have hr := smooth ha hb T
  have hm := moving_tensor hr (by norm_num) N
  have hF := (singularShear_current N).1
  have hi := hm.interior hT.le shearBasis_orthonormal hF
    (tensor_equation hr (shear_equation a T) N)
  exact ⟨_, (hi.weak hT.le).compact hT zero_lt_one (EuclideanSpace.basisFun (Fin 2) ℝ)
    NegSobolev.zero DivergenceFreeKernel.zero.div_mem hF.measurable⟩

theorem flux_zero (hT : 0 < T) :
    CompactFluxEquation 0 (shearField singularProfile) reference shearBasis 1 T :=
  (smooth le_rfl zero_le_one T).compactFlux hT NegSobolev.zero DivergenceFreeKernel.zero.div_mem
    shearBasis_orthonormal (singularShear_current 1).1 (shear_equation 0 T)

theorem line_slab (hT : 0 < T) (hN : 0 < N) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hw : CompactEntropySolution (particles a T N) w shearBasis
      (shearField singularProfile) 0 lineKernel 1 T) :
    GradientSlab (particles a T N) w shearBasis T := by
  obtain ⟨B,hr⟩ := regularity hT.le
  exact (theorem1_w1_marginal_fisher hN hT zero_lt_one (by norm_num : (0:ℝ) < 1/2)
    (EuclideanSpace.basisFun (Fin 2) ℝ) lineKernel_mem lineKernel_solenoidal.div_mem
    (singularShear_current N).1 hr (flux hT) hw
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (initial hT.le hN ha hb))).joint

/-- A single bounded test detects the square of the perturbation in
the per-particle relative entropy. -/
theorem initial_lower (hT : 0 ≤ T) (hN : 0 < N) (ha : 0 ≤ a) (hb : a ≤ 1) :
    ENNReal.ofReal (a^2 / 8192) ≤
      particleKL (torusVolume 2) (particles a T N 0) (reference 0) := by
  rw [particles_eq a N (left_mem_Icc.mpr hT)]
  have hp := smooth ha hb 0
  have hq := smooth le_rfl zero_le_one 0
  have h := particleKL_tensor_observation hN
    (ae_of_all _ fun x => (positive ha hb le_rfl x).le) (hp.mass 0 (by simp))
    (positive le_rfl zero_le_one le_rfl) (hq.slice 0).1.continuous.measurable
    (hq.mass 0 (by simp)) (centered 1).measurable (centered 1).bound
  rw [cosine_moment (n := 1) (by decide), cosine_moment (n := 1) (by decide)] at h
  refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans h
  norm_num [coeff, weight, gain]
  ring

end Checks.TwoModes

end JabinWang
