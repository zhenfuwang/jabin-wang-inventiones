import JabinWang.JFA.Weighting
import JabinWang.ExistenceLower

/-!
# Entropy at a time slice on a noncompact space

A second moment of the logarithm of the reference density controls
the change between the two entropies. All measures are allowed to
have infinite volume before the change of reference.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal
variable {Y I : Type*} [MeasurableSpace Y] {m : Measure Y} {p q : Y → ℝ}
    {G : Weighting m} {E B : ℝ}

def Weighting.logSq (G : Weighting m) (y : Y) := Real.log (G.g y) ^ 2

theorem Weighting.logSq_measurable (G : Weighting m) :
    Measurable G.logSq := G.measurable.log.pow_const 2

theorem Weighting.logSq_nonneg (G : Weighting m) (y : Y) :
    0 ≤ G.logSq y := sq_nonneg _

def correction (G : Weighting m) (p : Y → ℝ) := ∫ y, p y * Real.log (G.g y) ∂m

theorem Moment.log_integrable (h : Moment m p G.logSq B) (hp : Density m p) :
    Integrable (fun y => p y * Real.log (G.g y)) m := by
  refine (hp.integrable.add h.integrable).mono'
    (hp.measurable.mul G.measurable.log).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (hp.nonneg y),Real.norm_eq_abs,Pi.add_apply]
  change p y * _ ≤ p y + p y * G.logSq y
  rw [← mul_one_add]
  exact mul_le_mul_of_nonneg_left (by
    unfold Weighting.logSq
    nlinarith [sq_nonneg (|Real.log (G.g y)|-1),sq_abs (Real.log (G.g y))]) (hp.nonneg y)

theorem Moment.correction_bound (h : Moment m p G.logSq B) (hp : Density m p) :
    |correction G p| ≤ 1 + B := by
  refine abs_integral_le_integral_abs.trans ?_
  have he (y) : |p y * Real.log (G.g y)| ≤ p y + p y * G.logSq y := by
    rw [abs_mul,abs_of_nonneg (hp.nonneg y),← mul_one_add]
    exact mul_le_mul_of_nonneg_left (by
      unfold Weighting.logSq
      nlinarith [sq_nonneg (|Real.log (G.g y)|-1),sq_abs (Real.log (G.g y))]) (hp.nonneg y)
  refine (integral_mono (h.log_integrable hp).abs (hp.integrable.add h.integrable) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hp.integrable h.integrable, hp.mass]
  exact add_le_add le_rfl h.bound

structure Slice (G : Weighting m) (p : Y → ℝ) (E B : ℝ) : Prop extends Density m p where
  finite : Integrable (boltz p) m
  entropy : H m p ≤ E
  tail : Moment m p G.logSq B

namespace Slice
variable (s : Slice G p E B)
include s

theorem relative : Integrable (boltz (G.scale p)) G.base ∧
    H G.base (G.scale p) = H m p - correction G p := by
  unfold H
  rw [G.integrable, G.integral, G.boltz_scale]
  exact ⟨s.finite.sub (s.tail.log_integrable s.toDensity),
    integral_sub s.finite (s.tail.log_integrable s.toDensity)⟩

theorem relative_le : H G.base (G.scale p) ≤ E + (1+B) := by
  rw [s.relative.2]
  linarith only [s.entropy,(abs_le.mp (s.tail.correction_bound s.toDensity)).1]

theorem lower (hg : Density m G.g) : -(1+B) ≤ H m p := by
  haveI : IsProbabilityMeasure G.base := hg.probability
  have hd := G.scale_density s.toDensity
  have hz : 0 ≤ H G.base (G.scale p) := by
    have h := entropyTest_le (ν := G.base) (q := fun _ => 1) hd.ae_nonneg
      (ae_of_all _ fun _ => zero_lt_one) hd.mass (by simp)
      (by simpa only [div_one] using s.relative.1) (measurable_const (a := (0:ℝ)))
      ⟨0,fun _ => by simp⟩
    simpa [entropyTest,H,boltz] using h
  rw [s.relative.2] at hz
  linarith only [hz,(abs_le.mp (s.tail.correction_bound s.toDensity)).1]

end Slice

theorem slice_limit {U : Ultrafilter I} {u : I → Y → ℝ}
    (hg : Density m G.g) (hs : ∀ i, Slice G (u i) E B) :
    ∃ p, Density m p ∧ Weak m U u p := by
  letI : IsProbabilityMeasure G.base := hg.probability
  have hd (i) := G.scale_density (hs i).toDensity
  obtain ⟨q,hq,hq',hq1,hconv⟩ := density_limit_ultrafilter (U := U) (m := G.base)
    (p := fun i => G.scale (u i)) (C := E + (1+B))
    (fun i => (hd i).nonneg) (fun i => (hd i).measurable)
    (Eventually.of_forall fun i => (hd i).mass)
    (Eventually.of_forall fun i => ⟨(hs i).relative.1,(hs i).relative_le⟩)
  refine ⟨G.restore q,G.restore_density ⟨hq,hq',hq1⟩,?_⟩
  simpa only [Weighting.restore_scale] using G.weak_restore
    (u := fun i => G.scale (u i)) (l := U) (q := q) (weak_of_bounded hconv)

end
end JabinWang.JFA.Split
