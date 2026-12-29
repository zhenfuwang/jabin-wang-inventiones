import JabinWang.JFA.Walk
import JabinWang.JFA.Spacetime
import JabinWang.JFA.Dissipation

/-!
# Probability and entropy under a volume-preserving flow

The inverse is allowed to be an inverse only almost everywhere.
The time maps need not form a group.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Split
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] {m : Measure Y} {p : Y → ℝ} {T : ℝ}

theorem Split.Shuffle.image (D : Split.Shuffle m) (hp : Density m p) :
    MeasurePreserving D.fwd (lawOfDensity m p) (lawOfDensity m (D.push p)) := by
  haveI := hp.probability
  haveI := (D.density hp).probability
  refine ⟨D.mp.measurable,?_⟩
  ext s hs
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hs
  have he : (∫ y, g y ∂(lawOfDensity m p).map D.fwd) =
      ∫ y, g y ∂lawOfDensity m (D.push p) := by
    rw [integral_map D.mp.measurable.aemeasurable hg.aestronglyMeasurable,
      hp.integral,(D.density hp).integral]
    exact (D.change hp.measurable hg).symm
  simp only [g,integral_indicator_const _ hs,smul_eq_mul,mul_one,measureReal_def] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

structure VolumeFlow (m : Measure Y) where
  step : ℝ → Split.Shuffle m
  forward : Measurable (fun w : ℝ × Y => (step w.1).fwd w.2)
  backward : Measurable (fun w : ℝ × Y => (step w.1).back w.2)
  start : (step 0).back = id

namespace VolumeFlow
variable (D : VolumeFlow m)

def path (p : Y → ℝ) (s : ℝ) := (D.step s).push p

@[simp] theorem initial (p : Y → ℝ) : D.path p 0 = p := by
  simp [path,Split.Shuffle.push,D.start]

theorem density (hp : Density m p) (T : ℝ) : DensityPath m (D.path p) T :=
  ⟨hp.measurable.comp D.backward,fun s _ => (D.step s).density hp⟩

theorem image (hp : Density m p) (t : ℝ) :
    MeasurePreserving (D.step t).fwd (lawOfDensity m p) (laws m (D.path p) t) :=
  (D.step t).image hp

theorem entropy (hp : Density m p) (hi : Integrable (Split.boltz p) m)
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] (T : ℝ) :
    Dissipates m (D.path p) (0 : ℝ → Y → ι → V) 0 T := by
  have hz : fisher 0 (0 : ℝ → Y → ι → V) = fun _ _ => 0 := by
    funext s y
    simp [fisher,dissipation]
  have hf (s : ℝ) : Integrable (fun y => Real.log (D.path p s y)) (laws m (D.path p) s) :=
    ((D.step s).density hp).weighted _ |>.mpr ((D.step s).finite hi)
  refine ⟨le_rfl,(D.step 0).density hp,hf 0,hz.symm ▸ PathIntegrable.zero _ _,?_⟩
  refine ae_of_all _ fun t => ⟨(D.step t).density hp,hf t,?_⟩
  have he (s) : logMean m (D.path p s) (D.path p s) = Split.H m p := by
    have hs : Density m (D.path p s) := (D.step s).density hp
    rw [logMean,hs.integral]
    exact (D.step s).entropy hp
  rw [he,he,hz]
  simp [accumulated]

def lift (w : ℝ × Y) : ℝ × Y := (w.1,(D.step w.1).fwd w.2)

theorem lift_image [SigmaFinite m] (hp : Density m p) (hT : 0 ≤ T) :
    MeasurePreserving D.lift (cylinder (lawOfDensity m p) T) (flow m (D.path p) T) := by
  haveI := hp.probability
  have hu := D.density hp T
  haveI := hu.finite
  haveI : IsFiniteMeasure (cylinder (lawOfDensity m p) T) := by unfold cylinder; infer_instance
  have hm : Measurable D.lift := measurable_fst.prodMk D.forward
  refine ⟨hm,?_⟩
  ext s hs
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hs
  have hi : Integrable g (flow m (D.path p) T) := (integrable_const _).indicator hs
  have hj : Integrable (g ∘ D.lift) (cylinder (lawOfDensity m p) T) :=
    Integrable.of_bound (hg.comp hm).aestronglyMeasurable 1 (ae_of_all _ fun w => by
      by_cases hw : D.lift w ∈ s <;> simp [g,hw])
  have he : (∫ w, g w ∂(cylinder (lawOfDensity m p) T).map D.lift) =
      ∫ w, g w ∂flow m (D.path p) T := by
    rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,hu.integral hi hT,
      accumulated,intervalIntegral.integral_of_le hT,restrict_Ioc_eq_restrict_Icc]
    refine (integral_prod _ hj).trans (integral_congr_ae (ae_of_all _ fun r => ?_))
    have h : Measurable (fun y => g (r,y)) := hg.comp measurable_prodMk_left
    have he := integral_map (μ := lawOfDensity m p) (D.step r).mp.measurable.aemeasurable
      h.aestronglyMeasurable
    rw [(D.image hp r).map_eq] at he
    exact he.symm
  simp only [g,integral_indicator_const _ hs,smul_eq_mul,mul_one,measureReal_def] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

end VolumeFlow


end
end JabinWang.JFA
