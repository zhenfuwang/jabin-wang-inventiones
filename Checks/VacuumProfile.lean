import Checks.HeatProfile
import Checks.Drift.Shear
import JabinWang.InviscidSelected
import JabinWang.ShearInteraction

/-!
# A nonnegative reference with zeros along an entire circle
-/

namespace JabinWang
open MeasureTheory Real Set Filter Inviscid
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace Checks.VacuumShear

variable {T t σ τ B C : ℝ}


noncomputable def amplitude (σ t : ℝ) := exp (-(2 * π)^2 * σ * t)

noncomputable def profile (σ t : ℝ) (x : Cell 2) :=
  1 + amplitude σ t * cosinePotential 1 x

theorem zero (σ : ℝ) :
    profile σ 0 (fun _ => 1/2) = 0 := by
  simp [profile,amplitude,cosinePotential]

theorem stationary (t : ℝ) : profile 0 t = profile 0 0 := by
  funext x
  simp [profile,amplitude]

theorem initial (σ τ : ℝ) : profile σ 0 = profile τ 0 := by
  funext x
  simp [profile,amplitude]

theorem amplitude_le (hσ : 0 ≤ σ) (ht : 0 ≤ t) : amplitude σ t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hσ) ht)

theorem amplitude_pos (σ t : ℝ) : 0 < amplitude σ t := exp_pos _

theorem bounds (hσ : 0 ≤ σ) (ht : 0 ≤ t) (x : Cell 2) :
    profile σ t x ∈ Icc 0 2 := by
  have hb := mul_le_mul_of_nonneg_left (neg_one_le_cos (x 1 * (2 * π))) (amplitude_pos σ t).le
  have hc := mul_le_mul_of_nonneg_left (cos_le_one (x 1 * (2 * π))) (amplitude_pos σ t).le
  unfold profile cosinePotential
  constructor <;> linarith [amplitude_le hσ ht]

theorem smooth (hσ : 0 ≤ σ) (T : ℝ) : SmoothReference (profile σ) T 0 := by
  have hc := cosine_pair (1 : Fin 2)
  refine ⟨?_, fun s b x => ?_, fun s hs x => (bounds hσ hs.1 x).1, fun s _ => ?_⟩
  · have ha : ContDiff ℝ ∞ (fun z : ℝ × Cell 2 => amplitude σ z.1) := by
      unfold amplitude
      fun_prop
    exact contDiff_const.add (ha.mul (hc.test.1.comp contDiff_snd))
  · unfold profile
    rw [hc.test.2 b x]
  · have hm : ∫ x, cosinePotential (1 : Fin 2) x ∂torusVolume 2 = 0 := by
      simpa [repulsiveCosine, integral_neg] using repulsive_mean (1 : Fin 2)
    unfold profile
    rw [integral_add (integrable_const _) (hc.test.integrable.const_mul _), integral_const_mul, hm]
    simp

theorem horizontal (σ t : ℝ) : cellPartial 0 (profile σ t) = 0 := by
  funext x
  have hd := ((((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul_const (2 * π)).cos).const_mul
    (amplitude σ t)).const_add 1
  rw [cellPartial, show fderiv ℝ (profile σ t) x = _ from hd.fderiv]
  simp

theorem vertical (σ t : ℝ) : cellPartial 1 (profile σ t) =
    fun x => (-amplitude σ t * (2 * π)) * sin (x 1 * (2 * π)) := by
  funext x
  have hd := ((((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul_const (2 * π)).cos).const_mul
    (amplitude σ t)).const_add 1
  rw [cellPartial, show fderiv ℝ (profile σ t) x = _ from hd.fderiv]
  simp
  ring

theorem heat (σ t : ℝ) (x : Cell 2) :
    deriv (fun u => profile σ u x) t =
      σ * ∑ j, cellPartial j (cellPartial j (profile σ t)) x := by
  have ht := ((((hasDerivAt_id' t).const_mul (-(2 * π)^2 * σ)).exp).mul_const
    (cosinePotential (1 : Fin 2) x)).const_add 1
  have hd := (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).mul_const (2 * π)).sin).const_mul
    (-amplitude σ t * (2 * π))
  rw [show deriv (fun u => profile σ u x) t = _ from ht.deriv,
    Fin.sum_univ_two, horizontal, vertical, cellPartial, cellPartial, hd.fderiv]
  simp [cosinePotential,amplitude]
  ring

theorem reference (hσ : 0 ≤ σ) (hT : 0 ≤ T) :
    W1Reference (profile σ) T 0 2 (2 * π) := by
  have h := smooth hσ T
  refine ⟨h.smooth.continuous.measurable,h.periodic 0,h.mass 0 (left_mem_Icc.mpr hT),
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => ae_of_all _ (h.lower t ht),
    ?_, by norm_num, by positivity⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine ⟨ae_of_all _ fun x => (abs_of_nonneg (h.lower t ht x)).le.trans (bounds hσ ht.1 x).2,
    _,(h.slice t).w11, ?_⟩
  intro j
  fin_cases j
  · simp [horizontal,Real.pi_pos.le]
  · refine ae_of_all _ fun x => ?_
    change |cellPartial 1 (profile σ t) x| ≤ 2 * π
    rw [vertical,abs_mul,abs_mul,abs_neg,abs_of_pos (amplitude_pos _ _),
      abs_of_pos (by positivity : 0 < 2 * π)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (amplitude_le hσ ht.1) (by positivity))
      (abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem circle (t : ℝ) (x : Cell 2) (hx : x 1 = 1/2) : profile 0 t x = 0 := by
  simp [profile,amplitude,cosinePotential,hx]

theorem no_floor (t : ℝ) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ᵐ x ∂torusVolume 2, c ≤ profile 0 t x := by
  intro h
  have hr := smooth (le_refl 0) t
  have ha := periodic_ae_of_cell (p := fun z => c ≤ z) (hr.periodic t) h
  have ho : IsOpen {x | profile 0 t x < c} :=
    isOpen_lt (hr.slice t).1.continuous continuous_const
  have hm : (fun _ => 1/2) ∈ {x | profile 0 t x < c} := by
    change profile 0 t (fun _ => 1/2) < c
    rw [stationary t,zero]
    exact hc
  obtain ⟨x,hx,hx'⟩ := (Measure.dense_of_ae ha).exists_mem_open ho ⟨_,hm⟩
  exact (show c ≤ profile 0 t x from hx).not_gt (show profile 0 t x < c from hx')

end Checks.VacuumShear

end JabinWang
