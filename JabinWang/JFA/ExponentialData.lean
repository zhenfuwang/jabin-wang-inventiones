import JabinWang.JFA.LogLipschitz
import JabinWang.JFA.LogWeight

/-!
# An explicit radial density with exponential tails

The density is continuous, strictly positive, and nonsmooth at the
origin. It has a finite second moment. Its logarithm is Lipschitz for
the product norm on phase space.
-/

namespace JabinWang.JFA.Examples
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radial (x : E) := Real.exp (-(decay E + 2) * ‖x‖)

theorem radial_pos (x : E) : 0 < radial x := Real.exp_pos _

theorem radial_le (x : E) : radial x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by have := decay_pos E; linarith)) (norm_nonneg _))

theorem radial_continuous : Continuous (radial (E := E)) := by unfold radial; fun_prop

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (m : Measure E) [m.IsAddHaarMeasure]

theorem radial_integrable : Integrable radial m := by
  refine (exp_norm_integrable m).mono' radial_continuous.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (radial_pos x).le,radial,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem normalizer_pos : 0 < ∫ x, radial x ∂m := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (radial_pos x).le) (radial_integrable m)]
  rw [show Function.support (radial (E := E)) = univ from
    Set.eq_univ_of_forall fun x => (radial_pos x).ne']
  exact isOpen_univ.measure_pos m Set.univ_nonempty

def model (m : Measure E) (x : E) := radial x / ∫ y, radial y ∂m

theorem model_pos (x : E) : 0 < model m x :=
  div_pos (radial_pos x) (normalizer_pos m)

omit [m.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem model_continuous : Continuous (model m) :=
  radial_continuous.div_const _

theorem model_density : Density m (model m) := by
  refine ⟨(model_continuous m).measurable,fun z => (model_pos m z).le,?_⟩
  unfold model
  rw [integral_div]
  exact div_self (normalizer_pos m).ne'

theorem model_log (x y : E) :
    dist (Real.log (model m x)) (Real.log (model m y)) ≤ (decay E + 2) * dist x y := by
  have h := decay_pos E
  rw [Real.dist_eq,model,model,Real.log_div (radial_pos x).ne' (normalizer_pos m).ne',
    Real.log_div (radial_pos y).ne' (normalizer_pos m).ne',sub_sub_sub_cancel_right,
    radial,radial,Real.log_exp,Real.log_exp,← mul_sub,abs_mul,abs_neg,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y |>.trans_eq (dist_eq_norm _ _).symm)
    (by positivity)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure (Phase V)) [μ.IsAddHaarMeasure]

theorem model_datum {δ : ℝ} (hd : 0 < δ) :
    SobolevDatum μ μ (model μ) (initialX (model μ)) (initialG (model μ)) δ :=
  SobolevDatum.of_log_lipschitz (model_density μ) (model_pos μ)
    (fun z => div_le_div_of_nonneg_right (radial_le z) (normalizer_pos μ).le)
    (by have := decay_pos (Phase V); linarith) (model_log μ) hd

theorem model_moment : Integrable (phaseMoment 1) (lawOfDensity μ (model μ)) := by
  apply ((model_density μ).weighted _).mpr
  have hi : Integrable (fun z : Phase V => radial z * phaseMoment 1 z) μ := by
    refine ((exp_norm_integrable μ).const_mul 3).mono'
      (radial_continuous.mul (phaseMoment_continuous zero_le_one)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have he : 1 + ‖z‖ ≤ Real.exp ‖z‖ := by simpa [add_comm] using Real.add_one_le_exp ‖z‖
    have hx := (norm_fst_le z).trans ((le_add_of_nonneg_left zero_le_one).trans he)
    have hv := (norm_snd_le z).trans ((le_add_of_nonneg_left zero_le_one).trans he)
    have ht : phaseMoment 1 z ≤ 3 * (Real.exp ‖z‖)^2 := by
      simp only [phaseMoment,mul_one,Real.rpow_two]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2,pow_le_pow_left₀ (norm_nonneg _) hv 2,
        norm_nonneg z]
    rw [Real.norm_of_nonneg (mul_nonneg (radial_pos z).le (phaseMoment_pos _ _).le)]
    refine (mul_le_mul_of_nonneg_left ht (radial_pos z).le).trans_eq ?_
    rw [radial,sq,mul_left_comm,← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  apply (hi.div_const (∫ z, radial z ∂μ)).congr
  exact ae_of_all _ fun z => (div_mul_eq_mul_div _ _ _).symm

end
end JabinWang.JFA.Examples
