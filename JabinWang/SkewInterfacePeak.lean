import JabinWang.SkewInterface

/-!
# Concentration at a face of the periodic cell
-/

namespace JabinWang

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

namespace Skew

namespace Potential

variable {d m : ℕ} {a : ℝ}

def peak (r : ℝ) : ℝ := (1 + Real.cos (r * (2 * Real.pi))) / 2

theorem peak_bounds (r : ℝ) : peak r ∈ Icc (0 : ℝ) 1 := by
  have h := Real.abs_cos_le_one (r * (2 * Real.pi))
  unfold peak
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

theorem peak_test (j : Fin d) (n : ℕ) : PeriodicTest (fun x => peak (x j) ^ n) := by
  refine ⟨by unfold peak; fun_prop, fun b x => ?_⟩
  simp only [peak, Pi.add_apply, add_mul, Real.cos_add_int_mul_two_pi]

theorem peak_decay (ha : a ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ => peak a ^ n) atTop (𝓝 0) := by
  have hp : 0 < a * (2 * Real.pi) := mul_pos ha.1 (by positivity)
  have hlt : a * (2 * Real.pi) < 2 * Real.pi := mul_lt_of_lt_one_left (by positivity) ha.2
  have hc := (Real.cos_le_one _).lt_of_ne
    (mt (Real.cos_eq_one_iff_of_lt_of_lt
      ((neg_lt_zero.mpr (by positivity : 0 < 2 * Real.pi)).trans hp) hlt).mp hp.ne')
  apply tendsto_pow_atTop_nhds_zero_of_lt_one (peak_bounds a).1
  unfold peak
  linarith only [hc]

theorem integral_peak (j : Fin d) {g : Cell d → ℝ} (hg : Integrable g (torusVolume d)) :
    Tendsto (fun n : ℕ => ∫ x, g x * peak (x j) ^ n ∂torusVolume d) atTop (𝓝 0) := by
  have ha : ∀ᵐ y ∂volume.restrict (Ico (0 : ℝ) 1), y ∈ Ioo (0 : ℝ) 1 := by
    rw [restrict_Ico_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  rw [← integral_zero (μ := torusVolume d) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => hg.aestronglyMeasurable.mul (peak_test j n).1.continuous.aestronglyMeasurable)
    hg.norm (fun n => ae_of_all _ fun x => ?_) ?_
  · rw [norm_mul, Real.norm_eq_abs (peak (x j) ^ n), abs_of_nonneg
      (pow_nonneg (peak_bounds _).1 n)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (peak_bounds _).1 (peak_bounds _).2)
  filter_upwards [(torus_projection j).quasiMeasurePreserving.ae ha] with x hx
  simpa using (peak_decay hx).const_mul (g x)

theorem peak_action {i j : Fin (m+1)} (hij : i ≠ j) (ha : a ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n : ℕ => potentialKernel (band i j a).coeff i
      (fun x => peak (x j) ^ n)) atTop (𝓝 1) := by
  have he : peak 0 = 1 := by norm_num [peak]
  simpa [band_action hij ha i (peak_test j _), he] using (peak_decay ha).const_sub 1

theorem band_singular {i j : Fin (m+1)} (hij : i ≠ j) (ha : a ∈ Ioo (0:ℝ) 1) :
    ¬ ∃ g : Cell (m+1) → ℝ, Integrable g (torusVolume (m+1)) ∧
      ∀ φ, PeriodicTest φ → potentialKernel (band i j a).coeff i φ =
        ∫ x, g x * φ x ∂torusVolume (m+1) := by
  rintro ⟨g,hg,he⟩
  exact one_ne_zero (tendsto_nhds_unique_of_eventuallyEq (peak_action hij ha) (integral_peak j hg)
    (Eventually.of_forall fun n => he _ (peak_test j n)))

end Potential

end Skew

end

end JabinWang
