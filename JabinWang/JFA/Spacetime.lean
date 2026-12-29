import JabinWang.JFA.TimeIntegral
import JabinWang.JFA.EntropyTrace

/-!
# Space-time integration for a density path

Fubini converts the distributional formulation on the cylinder into
the iterated integrals used in entropy estimates.
-/

namespace JabinWang.JFA

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {p : ℝ → Y → ℝ} {t T : ℝ}
  {f : ℝ × Y → ℝ}

/-- The volume of the time cylinder. -/
def cylinder (m : Measure Y) (T : ℝ) := (volume.restrict (Icc 0 T)).prod m

/-- The space-time law with time marginal equal to restricted Lebesgue measure. -/
def flow (m : Measure Y) (p : ℝ → Y → ℝ) (T : ℝ) :=
  lawOfDensity (cylinder m T) (Function.uncurry p)

/-- A jointly measurable probability path, specified at every trace. -/
structure DensityPath (m : Measure Y) (p : ℝ → Y → ℝ) (T : ℝ) : Prop where
  measurable : Measurable (Function.uncurry p)
  density : ∀ t ∈ Icc 0 T, Density m (p t)

variable [SigmaFinite m]

theorem cylinder_eq (m : Measure Y) [SigmaFinite m] (T : ℝ) :
    cylinder m T = ((volume : Measure ℝ).prod m).restrict (Icc 0 T ×ˢ univ) := by
  rw [cylinder, ← Measure.prod_restrict, Measure.restrict_univ]

theorem flow_eq (m : Measure Y) [SigmaFinite m] (p : ℝ → Y → ℝ) (T : ℝ) :
    flow m p T = (lawOfDensity ((volume : Measure ℝ).prod m)
      (Function.uncurry p)).restrict (Icc 0 T ×ˢ univ) := by
  rw [flow, cylinder_eq, lawOfDensity, lawOfDensity,
    restrict_withDensity (measurableSet_Icc.prod MeasurableSet.univ)]

theorem flow_mono (m : Measure Y) [SigmaFinite m] (p : ℝ → Y → ℝ) (ht : t ≤ T) :
    flow m p t ≤ flow m p T := by
  rw [flow_eq,flow_eq]
  exact Measure.restrict_mono (prod_mono (Icc_subset_Icc_right ht) (Subset.refl _)) le_rfl

theorem flow_time (m : Measure Y) [SigmaFinite m] (p : ℝ → Y → ℝ) (T : ℝ) :
    ∀ᵐ w ∂flow m p T, w.1 ∈ Icc 0 T := by
  rw [flow_eq]
  exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun _ h => h.1

theorem flow_ac (m : Measure Y) (p : ℝ → Y → ℝ) (T : ℝ) :
    flow m p T ≪ cylinder m T := withDensity_absolutelyContinuous _ _

namespace DensityPath

variable (h : DensityPath m p T)
include h

omit [SigmaFinite m] in
theorem restrict (ht : t ≤ T) : DensityPath m p t :=
  ⟨h.measurable,fun s hs => h.density s (Icc_subset_Icc_right ht hs)⟩

theorem nonneg : ∀ᵐ w ∂cylinder m T, 0 ≤ Function.uncurry p w := by
  rw [cylinder_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with w hw
  exact (h.density w.1 hw.1).nonneg _

theorem integrable : Integrable (Function.uncurry p) (cylinder m T) := by
  rw [cylinder,integrable_prod_iff h.measurable.aestronglyMeasurable]
  refine ⟨?_, (integrable_const (1:ℝ)).congr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (h.density s hs).integrable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    change 1 = ∫ y, ‖p s y‖ ∂m
    simp_rw [fun y => Real.norm_of_nonneg ((h.density s hs).nonneg y)]
    exact (h.density s hs).mass.symm

theorem finite : IsFiniteMeasure (flow m p T) := by
  constructor
  rw [flow,lawOfDensity,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable h.nonneg]
  exact ENNReal.ofReal_lt_top

theorem integral (hf : Integrable f (flow m p T)) (hT : 0 ≤ T) :
    (∫ w, f w ∂flow m p T) = accumulated (laws m p) (Function.curry f) T := by
  have hi := (density_integrable h.measurable h.nonneg f).mp hf
  rw [flow,density_integral h.measurable h.nonneg,cylinder,integral_prod _ hi,
    accumulated,intervalIntegral.integral_of_le hT,restrict_Ioc_eq_restrict_Icc]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ((h.density s hs).integral _).symm

theorem path (hf : Integrable f (flow m p T)) (hT : 0 ≤ T) :
    PathIntegrable (laws m p) (Function.curry f) T := by
  have hi := (density_integrable h.measurable h.nonneg f).mp hf
  unfold cylinder at hi
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc,hi.prod_right_ae] with s hs hsi
    exact ((h.density s hs).weighted _).mpr hsi
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    refine hi.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((h.density s hs).integral _).symm

theorem of_nonneg (hf : Measurable f) (hn : ∀ w, 0 ≤ f w) (hT : 0 ≤ T)
    (hi : PathIntegrable (laws m p) (Function.curry f) T) :
    Integrable f (flow m p T) := by
  rw [flow, density_integrable h.measurable h.nonneg, cylinder,
    integrable_prod_iff (h.measurable.mul hf).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hi.space] with s hs hsi
    exact ((h.density s hs).weighted _).mp hsi
  · refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hi.time).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [laws,(h.density s hs).integral]
    exact integral_congr_ae (ae_of_all _ fun y =>
      (Real.norm_of_nonneg (mul_nonneg ((h.density s hs).nonneg y) (hn (s,y)))).symm)

end DensityPath
end
end JabinWang.JFA
