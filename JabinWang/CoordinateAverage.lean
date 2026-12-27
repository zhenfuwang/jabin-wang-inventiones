import JabinWang.CoordinateL1

/-!
# Averaging and integrating along a coordinate circle

The centered primitive is the integral against the kernel
1_{(0,t]}(s) - t, whose absolute value is at most one. This gives
the same uniform bound for the primitive and the mean.
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {f : Cell d → ℝ} {j : Fin d} {B : ℝ}

theorem circlePrimitive_norm {u : ℝ → ℝ} (hi : Integrable u (volume.restrict (Ico 0 1)))
    (x : ℝ) : ‖circlePrimitive u x‖ ≤ ∫ y in Ico (0 : ℝ) 1, ‖u y‖ := by
  let t := Int.fract x
  have ht : 0 ≤ t := Int.fract_nonneg x
  have ht' : t ≤ 1 := (Int.fract_lt_one x).le
  have hs := Ioc_subset_Ioc_right (a := (0 : ℝ)) ht'
  have hu : Integrable u (volume.restrict (Ioc 0 1)) := by rwa [← restrict_Ico_eq_restrict_Ioc]
  have he : circlePrimitive u x =
      ∫ y in Ioc (0 : ℝ) 1, (Ioc 0 t).indicator u y - t * u y := by
    rw [circlePrimitive, intervalIntegral.integral_of_le ht,
      integral_sub (hu.indicator measurableSet_Ioc) (hu.const_mul t), integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset hs, integral_const_mul]
    unfold circleCentered circleMean
    rw [integral_sub (hu.mono_measure (Measure.restrict_mono_set _ hs)) (integrable_const _),
      integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal ht, restrict_Ico_eq_restrict_Ioc]
  rw [he, restrict_Ico_eq_restrict_Ioc]
  refine norm_integral_le_of_norm_le hu.norm (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : y ∈ Ioc 0 t
  · rw [indicator_of_mem hy, ← one_sub_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht')]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht)
  · rw [indicator_of_notMem hy, zero_sub, norm_neg, norm_mul, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_left (norm_nonneg _) ht'

noncomputable def coordinateMean (f : Cell d → ℝ) (j : Fin d) (x : Cell d) :=
  circleMean (coordinateSection f j x)

noncomputable def coordinatePrimitive (f : Cell d → ℝ) (j : Fin d) (x : Cell d) :=
  circlePrimitive (coordinateSection f j x) (x j)

namespace CoordinateL1

theorem mean_measurable (h : CoordinateL1 f j B) : Measurable (coordinateMean f j) :=
  (coordinateSection_measurable h.measurable j).stronglyMeasurable.integral_prod_right'.measurable

theorem mean_bound (h : CoordinateL1 f j B) (x : Cell d) : |coordinateMean f j x| ≤ B :=
  (norm_integral_le_integral_norm _).trans (h.bound x)

theorem mean_periodic (h : CoordinateL1 f j B) (b : Fin d → ℤ) :
    Function.Periodic (coordinateMean f j) (fun i => (b i : ℝ)) := by
  intro x
  rw [coordinateMean, h.periodic_section, coordinateMean]

theorem mean_integrable (h : CoordinateL1 f j B) : Integrable (coordinateMean f j) (torusVolume d) :=
  Integrable.of_bound h.mean_measurable.aestronglyMeasurable B (ae_of_all _ h.mean_bound)

theorem primitive_measurable (h : CoordinateL1 f j B) : Measurable (coordinatePrimitive f j) := by
  let S := {z : Cell d × ℝ | 0 < z.2 ∧ z.2 ≤ Int.fract (z.1 j)}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd ((measurable_pi_apply j).comp measurable_fst).fract)
  let g := fun z : Cell d × ℝ => coordinateSection f j z.1 z.2 - coordinateMean f j z.1
  have hm : Measurable g :=
    (coordinateSection_measurable h.measurable j).sub (h.mean_measurable.comp measurable_fst)
  have he : coordinatePrimitive f j = fun x => ∫ y, S.indicator g (x, y) := by
    funext x
    rw [coordinatePrimitive, circlePrimitive, intervalIntegral.integral_of_le (Int.fract_nonneg _),
      ← integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  exact (hm.indicator hs).stronglyMeasurable.integral_prod_right'.measurable

theorem primitive_bound (h : CoordinateL1 f j B) (x : Cell d) : |coordinatePrimitive f j x| ≤ B :=
  (circlePrimitive_norm (h.lines x) (x j)).trans (h.bound x)

theorem primitive_periodic (h : CoordinateL1 f j B) (b : Fin d → ℤ) :
    Function.Periodic (coordinatePrimitive f j) (fun i => (b i : ℝ)) := by
  intro x
  rw [coordinatePrimitive, h.periodic_section, Pi.add_apply, circlePrimitive_periodic, coordinatePrimitive]

theorem primitive_integrable (h : CoordinateL1 f j B) :
    Integrable (coordinatePrimitive f j) (torusVolume d) :=
  Integrable.of_bound h.primitive_measurable.aestronglyMeasurable B (ae_of_all _ h.primitive_bound)

end CoordinateL1
end JabinWang
