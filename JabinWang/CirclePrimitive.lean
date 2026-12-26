import JabinWang.TimePrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.Floor

/-!
# A bounded primitive for an integrable profile on the circle

Subtracting the mean restores equality of the endpoint values of the
primitive. Exchanging the integrals proves the weak derivative identity
even for an unbounded profile.
-/

namespace JabinWang
open MeasureTheory Set

noncomputable def circleMean (u : ℝ → ℝ) : ℝ := ∫ x in Ico (0 : ℝ) 1, u x

noncomputable def circleCentered (u : ℝ → ℝ) (x : ℝ) : ℝ := u x - circleMean u

noncomputable def circlePrimitive (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..Int.fract x, circleCentered u y

variable {u : ℝ → ℝ}

theorem circleCentered_integrable (hi : Integrable u (volume.restrict (Ico 0 1))) :
    Integrable (circleCentered u) (volume.restrict (Ico 0 1)) :=
  hi.sub (integrable_const _)

theorem circleCentered_mean (hi : Integrable u (volume.restrict (Ico 0 1))) :
    circleMean (circleCentered u) = 0 := by
  unfold circleMean circleCentered
  rw [integral_sub hi (integrable_const _)]
  simp [circleMean]

theorem circlePrimitive_periodic (u : ℝ → ℝ) (n : ℤ) :
    Function.Periodic (circlePrimitive u) (n : ℝ) := by
  intro x
  simp only [circlePrimitive, Int.fract_add_intCast]

private theorem continuousOn_circleIntegral (hi : Integrable u (volume.restrict (Ico 0 1))) :
    ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, circleCentered u y) (Icc 0 1) := by
  have hu : IntervalIntegrable (circleCentered u) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← restrict_Ico_eq_restrict_Ioc]
    exact circleCentered_integrable hi
  have hc := intervalIntegral.continuousOn_primitive_interval' hu left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  exact hc

private theorem measurable_fract_comp {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 1)) :
    Measurable (fun x : ℝ => f (Int.fract x)) := by
  classical
  have hm := h.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) measurableSet_Icc
  have hf : Measurable (Int.fract : ℝ → ℝ) := measurable_id.fract
  convert hm.comp hf using 1
  funext x
  exact (piecewise_eq_of_mem _ _ _ (show Int.fract x ∈ Icc (0 : ℝ) 1 from
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)).symm

theorem circlePrimitive_bounded (hi : Integrable u (volume.restrict (Ico 0 1))) :
    Measurable (circlePrimitive u) ∧ ∃ B, ∀ x, ‖circlePrimitive u x‖ ≤ B := by
  have hc := continuousOn_circleIntegral hi
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨measurable_fract_comp hc, B, fun x => hB (Int.fract x) ?_⟩
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem circlePrimitive_parts (hi : Integrable u (volume.restrict (Ico 0 1)))
    {φ g : ℝ → ℝ} (hd : ∀ x, HasDerivAt φ (g x) x) (hg : Continuous g) :
    (∫ y in Ico (0 : ℝ) 1, circleCentered u y * φ y) =
      -(∫ y in Ico (0 : ℝ) 1, circlePrimitive u y * g y) := by
  have hu := circleCentered_integrable hi
  have hu' : IntervalIntegrable (circleCentered u) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← restrict_Ico_eq_restrict_Ioc]
    exact hu
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0 : ℝ) 1))
  have hφ : MemLp φ ⊤ (volume.restrict (Ico 0 1)) :=
    memLp_top_of_bound hc.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ico).mono fun x hx => hC x (Ico_subset_Icc_self hx))
  have hj : Integrable (fun y => circleCentered u y * φ y) (volume.restrict (Ico 0 1)) :=
    hu.mul_of_top_left hφ
  have hq (q : ℝ) : (∫ s in q..1, g s) = φ 1 - φ q :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hg.intervalIntegrable _ _)
  have ht := integral_past_future zero_le_one hu' (hg.intervalIntegrable 0 1)
  simp_rw [hq, mul_sub] at ht
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← restrict_Ico_eq_restrict_Ioc, integral_sub (hu.mul_const _) hj, integral_mul_const,
    show (∫ y in Ico (0 : ℝ) 1, circleCentered u y) = 0 from circleCentered_mean hi,
    zero_mul, zero_sub] at ht
  apply neg_injective
  rw [neg_neg]
  symm
  refine Eq.trans (integral_congr_ae ?_) ht
  filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
  simp only [circlePrimitive, Int.fract_eq_self.mpr hy]

end JabinWang
