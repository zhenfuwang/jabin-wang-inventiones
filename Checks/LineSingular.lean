import Checks.LineKernel
import Checks.Drift.SingularProfile

/-!
# The line interaction has no integrable density

Powers of a smooth periodic cosine peak converge to zero almost
everywhere in the cell and remain one on the line. In particular,
the action of the first component is neither zero nor integration
against a function in L¹.
-/

namespace JabinWang.Checks
open MeasureTheory Set Filter
open scoped Topology

noncomputable def linePeak (x : Cell 2) : ℝ :=
  (1 + Real.cos (x 1 * (2 * Real.pi))) / 2

theorem linePeak_bounds (x : Cell 2) : linePeak x ∈ Icc (0 : ℝ) 1 := by
  have h := Real.abs_cos_le_one (x 1 * (2 * Real.pi))
  unfold linePeak
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

theorem linePeak_test (n : ℕ) : PeriodicTest (fun x => linePeak x ^ n) := by
  refine ⟨by unfold linePeak; fun_prop, fun b x => ?_⟩
  simp only [linePeak, Pi.add_apply, add_mul, Real.cos_add_int_mul_two_pi]

theorem linePeak_vanish : ∀ᵐ x ∂torusVolume 2,
    Tendsto (fun n : ℕ => linePeak x ^ n) atTop (𝓝 0) := by
  have ha : ∀ᵐ y ∂volume.restrict (Ico (0 : ℝ) 1), y ∈ Ioo (0 : ℝ) 1 := by
    rw [restrict_Ico_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [shear_projection.quasiMeasurePreserving.ae ha] with x hx
  have hp : 0 < x 1 * (2 * Real.pi) := mul_pos hx.1 (by positivity)
  have hlt : x 1 * (2 * Real.pi) < 2 * Real.pi := mul_lt_of_lt_one_left (by positivity) hx.2
  have hc := (Real.cos_le_one _).lt_of_ne
    (mt (Real.cos_eq_one_iff_of_lt_of_lt
      ((neg_lt_zero.mpr (by positivity : 0 < 2 * Real.pi)).trans hp) hlt).mp hp.ne')
  apply tendsto_pow_atTop_nhds_zero_of_lt_one (linePeak_bounds x).1
  unfold linePeak
  linarith only [hc]

theorem linePeak_limit {g : Cell 2 → ℝ} (hg : Integrable g (torusVolume 2)) :
    Tendsto (fun n : ℕ => ∫ x, g x * linePeak x ^ n ∂torusVolume 2) atTop (𝓝 0) := by
  rw [← integral_zero (μ := torusVolume 2) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => hg.aestronglyMeasurable.mul (linePeak_test n).1.continuous.aestronglyMeasurable)
    hg.norm (fun n => ae_of_all _ fun x => ?_) ?_
  · rw [norm_mul, Real.norm_eq_abs (linePeak x ^ n), abs_of_nonneg
      (pow_nonneg (linePeak_bounds x).1 n)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (linePeak_bounds x).1 (linePeak_bounds x).2)
  · filter_upwards [linePeak_vanish] with x hx
    simpa using hx.const_mul (g x)

theorem lineKernel_limit :
    Tendsto (fun n : ℕ => lineKernel 0 (fun x => linePeak x ^ n)) atTop (𝓝 1) := by
  have h := (linePeak_limit (integrable_const (μ := torusVolume 2) (1 : ℝ))).const_sub 1
  have h1 (x : ℝ) : linePeak (MeasurableEquiv.finTwoArrow.symm (x, 0)) = 1 := by
    norm_num [linePeak]
  simp only [lineKernel, h1, one_pow]
  simpa using h

theorem lineKernel_not_integrable :
    ¬ ∃ g : Cell 2 → ℝ, Integrable g (torusVolume 2) ∧
      ∀ φ, PeriodicTest φ → lineKernel 0 φ = ∫ x, g x * φ x ∂torusVolume 2 := by
  rintro ⟨g, hg, he⟩
  exact one_ne_zero (tendsto_nhds_unique_of_eventuallyEq lineKernel_limit (linePeak_limit hg)
    (Eventually.of_forall fun n => he _ (linePeak_test n)))

end JabinWang.Checks
