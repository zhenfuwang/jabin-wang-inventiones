import Checks.ViscosityTime
import JabinWang.InviscidFree
import JabinWang.ShearInteraction

/-!
# A matching upper bound for the vanishing heat example

The same family that obstructs a horizon-independent coefficient in
(16) satisfies the time-dependent bound with a single constant for
all horizons and particle numbers.
-/

namespace JabinWang.Checks.VanishingHeat
open MeasureTheory Real Set Inviscid
open scoped ENNReal

variable {N : ℕ} {t : ℝ}

theorem function_solution (hN : 0 < N) (ht : 0 < t) :
    ∃ w, FunctionEntropySolution (heatParticles N (1 / N) t) w shearBasis 0 0 0 0 (1 / N) t := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hk : NegSobolev (functionKernel (0 : Fin 2 → Cell 2 → ℝ)) := by
    rw [kernel_zero]
    exact NegSobolev.zero
  have hd : DivergenceFreeKernel (functionKernel (0 : Fin 2 → Cell 2 → ℝ)) := by
    rw [kernel_zero]
    exact DivergenceFreeKernel.zero
  have h0 : absoluteKL (jointVolume N 2) (heatParticles N (1 / N) t 0) ≠ ∞ := by
    intro hh
    have hne := (initial hN ht.le).trans_ne initial_finite
    unfold jointVolume at hh
    rw [hh, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)] at hne
    exact hne rfl
  obtain ⟨w, hw⟩ := solution hN ht
  refine ⟨w, (functionEntropySolution_iff_compact ht (by positivity) e
    (integrable_zero 2) hk hd.div_mem (zero_field e) (fun _ => absolutePotential_zero 2)
    (absolutePotential_zero 2) h0).mpr ?_⟩
  rw [kernel_zero]
  exact hw

theorem stationary_bounds :
    ∃ G, 0 ≤ G ∧ ∀ t : ℝ, MomentBounds 0 (heatProfile 0) 0 G t ∧
      ScoreBound shearBasis (fun q => logScore (heatProfile 0 q)) G t := by
  have hK : VelocityBound (0 : Fin 2 → Cell 2 → ℝ) 0 := Or.inl (by simp)
  obtain ⟨G, hG, hm, hs⟩ := smooth_bounds (reference 1) (by norm_num)
    shearBasis_orthonormal hK
  obtain ⟨q, hq, hqt⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict
    (Filter.Eventually.and hm hs))).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  obtain ⟨hm', hs'⟩ := hq (Ioo_subset_Icc_self hqt)
  refine ⟨G, hG, fun t => ⟨?_, ?_⟩⟩
  · filter_upwards with s
    simpa only [stationary] using hm'
  · filter_upwards with s
    intro x
    simpa only [gradientVector, stationary] using hs' x

theorem linear_in_time :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ t : ℝ, 0 < t →
      ∀ᵐ s ∂volume.restrict (Icc 0 t),
        particleKL (torusVolume 2) (heatParticles N (1 / N) t s) (heatProfile 0 s) ≤
          ENNReal.ofReal (C * s / N) := by
  obtain ⟨G, hG, hh⟩ := stationary_bounds
  refine ⟨G ^ 2 / 4, by positivity, fun N hN t ht => ?_⟩
  obtain ⟨w, hw⟩ := function_solution hN ht
  have hp := (JointSolution.of_function shearBasis_orthonormal hw).empirical ht.le
    shearBasis_orthonormal (fun _ => rfl)
  have he := equation 0 t
  rw [← kernel_zero 2] at he
  have hu := theorem2_smooth hN ht (by positivity) (fun _ => rfl) (by norm_num : (0 : ℝ) < 1 / 2)
    shearBasis_orthonormal (zero_field _) (integrable_zero 2) le_rfl (le_refl 0) hG
    (by simp) rfl (reference t) he (hh t).1 (fun _ => (hh t).2) hp
  rw [add_zero] at hu
  filter_upwards [hu.free hN] with s hs
  rw [heatParticles_initial N ht.le, zero_add, mismatch_zero] at hs
  convert hs using 2
  ring

end JabinWang.Checks.VanishingHeat
