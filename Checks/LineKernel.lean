import JabinWang.FrobeniusSize
import Checks.Drift.ShearField
import JabinWang.DivergenceFreeKernel
import JabinWang.PeriodicJump

/-!
# A tangential interaction concentrated on a line

The horizontal component is the uniform measure on the horizontal circle
through the origin minus area measure. The vertical component is zero.
Integration by parts in the vertical direction gives a bounded potential,
while the horizontal derivative integrates to zero on each circle.
-/

namespace JabinWang.Checks
open MeasureTheory Set
open scoped ENNReal

noncomputable def lineKernel : KernelDistribution 2 :=
  fun i φ => if i = 0 then
    (∫ x in Ico (0 : ℝ) 1, φ (MeasurableEquiv.finTwoArrow.symm (x, 0))) -
      ∫ z, φ z ∂torusVolume 2
  else 0

theorem lineKernel_solenoidal : DivergenceFreeKernel lineKernel := by
  intro φ hφ
  simpa [kernelDiv, lineKernel, hφ.integral_partial] using horizontal_integral hφ 0

private theorem vertical_pairing {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) (x : ℝ) :
    φ (MeasurableEquiv.finTwoArrow.symm (x, 0)) -
      (∫ y in Ico (0 : ℝ) 1, φ (MeasurableEquiv.finTwoArrow.symm (x, y))) =
    -(∫ y in Ico (0 : ℝ) 1, periodicJump y *
      cellPartial 1 φ (MeasurableEquiv.finTwoArrow.symm (x, y))) := by
  let v : Cell 2 := Pi.single 1 1
  let z : Cell 2 := MeasurableEquiv.finTwoArrow.symm (x, 0)
  have he (y : ℝ) : MeasurableEquiv.finTwoArrow.symm (x, y) = z + y • v := by
    funext j
    fin_cases j <;> simp [v, z]
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => φ (z + t • v)) (cellPartial 1 φ (z + y • v)) y := by
    have hv : HasDerivAt (fun t : ℝ => z + t • v) v y := by
      simpa only [one_smul] using ((hasDerivAt_id' y).smul_const v).const_add z
    exact (hφ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hv
  have hc : Continuous (fun t : ℝ => cellPartial 1 φ (z + t • v)) :=
    (hφ.partial 1).1.continuous.comp (by fun_prop)
  have hp : φ (z + (0 : ℝ) • v) = φ (z + (1 : ℝ) • v) := by
    have hv : v = fun j => (((Pi.single 1 1 : Fin 2 → ℤ) j) : ℝ) := by
      ext j
      simp [v, Pi.single_apply, apply_ite]
    rw [zero_smul, add_zero, one_smul, hv, hφ.2 _ z]
  simp_rw [he]
  rw [restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    periodic_jump_by_parts hp (fun y _ => hd y) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_of_le zero_le_one]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [periodicJump_cell hy, mul_comm]

private theorem vertical_integral {g : Cell 2 → ℝ} (hg : Integrable g (torusVolume 2)) :
    (∫ z, g z ∂torusVolume 2) =
      ∫ x in Ico (0 : ℝ) 1, ∫ y in Ico (0 : ℝ) 1, g (MeasurableEquiv.finTwoArrow.symm (x, y)) ∧
    Integrable (fun x => ∫ y in Ico (0 : ℝ) 1, g (MeasurableEquiv.finTwoArrow.symm (x, y)))
      (volume.restrict (Ico 0 1)) := by
  let m := (volume : Measure ℝ).restrict (Ico 0 1)
  have he : torusVolume 2 = Measure.pi (fun _ : Fin 2 => m) :=
    Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ)) (fun _ => Ico 0 1)
  rw [he] at hg ⊢
  have hp := (measurePreserving_finTwoArrow m).symm MeasurableEquiv.finTwoArrow
  have hi := hp.integrable_comp_of_integrable hg
  exact ⟨(hp.integral_comp' g).symm.trans (integral_prod _ hi), hi.integral_prod_left⟩

private theorem lineKernel_action {φ : Cell 2 → ℝ} (hφ : PeriodicTest φ) :
    lineKernel 0 φ = -(∫ x, periodicJump (x 1) * cellPartial 1 φ x ∂torusVolume 2) := by
  have hv : Measurable (fun x : Cell 2 => periodicJump (x 1)) :=
    (measurable_pi_apply 1).neg.fract.sub_const _
  have hi := (hφ.partial 1).integrable.bdd_mul hv.aestronglyMeasurable
    ⟨1 / 2, fun x => periodicJump_bound (x 1)⟩
  obtain ⟨he, hh⟩ := vertical_integral hφ.integrable
  have hp : Integrable (fun x : ℝ => φ (MeasurableEquiv.finTwoArrow.symm (x, 0)))
      (volume.restrict (Ico 0 1)) := by
    obtain ⟨C, hC⟩ := hφ.bounded
    exact Integrable.of_bound (hφ.1.continuous.measurable.comp
      (MeasurableEquiv.finTwoArrow.symm.measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  rw [lineKernel, if_pos rfl, he, ← integral_sub hp hh, (vertical_integral hi).1, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ (vertical_pairing hφ))

/-- The vertical sawtooth provides a primitive of norm at most 1/2. -/
theorem lineKernel_frobenius_size : FrobeniusSize lineKernel (1 / 2) := by
  let V := fun (i j : Fin 2) (x : Cell 2) => if i = 0 ∧ j = 1 then periodicJump (x 1) else 0
  refine ⟨V, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i φ hφ
    fin_cases i
    · simpa [V, Fin.sum_univ_two] using lineKernel_action hφ
    · simp [V, lineKernel]
  · intro i j
    by_cases h : i = 0 ∧ j = 1
    · simp only [V, if_pos h]
      exact (measurable_pi_apply 1).neg.fract.sub_const _
    · simp only [V, if_neg h]
      exact measurable_const
  · intro i j b x
    simp only [V, periodicJump, Pi.add_apply, neg_add, ← sub_eq_add_neg, Int.fract_sub_intCast]
  · intro x
    simpa [V, Fin.sum_univ_two] using
      pow_le_pow_left₀ (norm_nonneg _) (periodicJump_bound (x 1)) 2

theorem lineKernel_size : PotentialSize lineKernel (1 / 2) :=
  lineKernel_frobenius_size.choose_spec.size

theorem lineKernel_mem : NegSobolev lineKernel := ⟨_, lineKernel_size⟩

end JabinWang.Checks
