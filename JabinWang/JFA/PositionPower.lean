import JabinWang.JFA.WalkPower
import JabinWang.JFA.WalkLyapunov

/-!
# Polynomial weights for free and periodic positions

On a periodic cell the position contribution can be omitted during
the iteration. A comparison on the cell recovers the original weight.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {dx dv : Measure V} {D : Translations dx} {k : ℝ}

structure PositionPower (D : Translations dx) where
  proj : V → V
  measurable : Measurable proj
  contraction : ∀ x, ‖proj x‖ ≤ ‖x‖
  stream_bound : ∀ {k h : ℝ}, 0 ≤ k → 0 < h → h ≤ 1 → ∀ x v,
    phasePower k (proj (D.wrap (x + h • v)),v) ≤
      phasePower k (proj x,v) * Real.exp (2*k*h)
  factor : ℝ
  positive : 0 < factor
  compare : ∀ᵐ x ∂dx, ∀ v, phaseRadius (x,v) ≤ phaseRadius (proj x,v) * factor

def freePower (dx : Measure V) [dx.IsAddHaarMeasure] : PositionPower (flat dx) where
  proj := id
  measurable := measurable_id
  contraction _ := le_rfl
  stream_bound hk hh hle x v := streamed_power hk hh hle (x,v)
  factor := 1
  positive := zero_lt_one
  compare := ae_of_all _ fun _ _ => by simp

def cellPower (C : TorusCell V) (dx : Measure V) [dx.IsAddHaarMeasure] :
    PositionPower (periodic C dx) where
  proj _ := 0
  measurable := measurable_const
  contraction x := by simp
  stream_bound hk hh _ _ v := le_mul_of_one_le_right (phasePower_pos _ _).le
    (Real.one_le_exp (by positivity))
  factor := 1 + C.size^2
  positive := by positivity
  compare := by
    filter_upwards [ae_restrict_mem C.region_open.measurableSet] with x hx
    intro v
    have he := pow_le_pow_left₀ (norm_nonneg _) (C.bounded (C.region_closed hx)).le 2
    simp only [phaseRadius,norm_zero]
    linarith [mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg C.size)]

namespace PositionPower
variable (P : PositionPower D)

def weight (k : ℝ) (z : Phase V) := phasePower k (P.proj z.1,z.2)

theorem measurable_weight (k : ℝ) : Measurable (P.weight k) :=
  (phasePower_smooth k).continuous.measurable.comp
    ((P.measurable.comp measurable_fst).prodMk measurable_snd)

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem weight_pos (k : ℝ) (z : Phase V) : 0 < P.weight k z := phasePower_pos _ _

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem weight_upper (hk : 0 ≤ k) (z : Phase V) :
    P.weight k z ≤ (3:ℝ)^k * phaseMoment k z := by
  refine le_trans ?_ (power_le_moment hk z)
  exact Real.rpow_le_rpow (phaseRadius_pos _).le (by
    simp only [phaseRadius]
    exact add_le_add (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _)
      (P.contraction _) _)) le_rfl) hk

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem weight_lower (dv : Measure V) [SigmaFinite dv] (hk : 0 ≤ k) :
    ∀ᵐ z ∂dx.prod dv, phaseMoment k z ≤ P.weight k z * (3 * P.factor^k) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.compare] with z hz
  refine (moment_le_power hk z).trans ?_
  have h := Real.rpow_le_rpow (phaseRadius_pos z).le (hz z.2) hk
  rw [Real.mul_rpow (phaseRadius_pos _).le P.positive.le] at h
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by
    unfold weight phasePower
    ring)

end PositionPower

end
end JabinWang.JFA.Split
