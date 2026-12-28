import JabinWang.ShearDensity
import JabinWang.ShearObstruction

/-!
# Exchangeable initial data concentrating near the pole
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

def bias (b : ℝ) (x : Cell (m+1)) := density b (transverse x)

def initial (N m : ℕ) (b : ℝ) : State N m → ℝ :=
  randomLabel N (bias b)

theorem bias_measurable (m : ℕ) (b : ℝ) : Measurable (bias (m := m) b) :=
  (density_measurable m b).comp (transverse_preserving m).measurable

theorem bias_nonneg (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) (x : Cell (m+1)) :
    0 ≤ bias b x :=
  density_nonneg hm hb hd _

theorem bias_finite (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    FiniteEntropyDensity (torusVolume (m+1)) (bias b) := by
  have h := finite hm hb hd
  have hv := (transverse_preserving m).integrable_comp_of_integrable h.finite
  refine ⟨ae_of_all _ (bias_nonneg hm hb hd),
    (integral_preserving (transverse_preserving m) (density_measurable m b)).trans h.mass,
    ?_⟩
  simpa only [Function.comp_apply,bias] using hv

theorem initial_measurable (N m : ℕ) (b : ℝ) : Measurable (initial N m b) :=
  randomLabel_measurable _ (bias_measurable m b)

theorem symmetric (N m : ℕ) (b : ℝ) :
    ExchangeableDensity (torusVolume (m+1)) (initial N m b) :=
  randomLabel_exchangeable _ _ _

theorem initial_finite (hN : 0 < N) (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    FiniteEntropyDensity (base N m) (initial N m b) ∧
    absoluteKL (base N m) (initial N m b) ≤ absoluteKL (torusVolume (m+1)) (bias b) :=
  randomLabel_entropy hN (bias_measurable m b) (bias_nonneg hm hb hd) (bias_finite hm hb hd)

theorem initial_KL (hN : 0 < N) (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    particleKL (torusVolume (m+1)) (initial N m b) (fun _ => 1) ≤
      absoluteKL (torusVolume (m+1)) (bias b) / N :=
  randomLabel_particleKL hN (bias_measurable m b) (bias_nonneg hm hb hd) (bias_finite hm hb hd)

theorem initial_chaos (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m) :
    Tendsto (fun N => particleKL (torusVolume (m+1)) (initial N m b) (fun _ => 1))
      atTop (𝓝 0) := by
  let C := absoluteKL (torusVolume (m+1)) (bias b)
  have hf := bias_finite hm hb hd
  have hc : C ≠ ⊤ := (absoluteKL_formula hf.nonneg hf.mass).1.mpr hf.finite
  have ht : Tendsto (fun N : ℕ => C.toReal / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hN),ENNReal.ofReal_toReal hc,
    ENNReal.ofReal_natCast]
  exact initial_KL hN hm hb hd

theorem initial_dominates (hm : 0 < m) (hb : 0 ≤ b) (hd : b < m)
    (i : Fin N) (x : State N m) :
    ((N : ℝ) * mass m b)⁻¹ * power b (observe i x) ≤ initial N m b x := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  rw [mul_inv, mul_assoc, ← div_eq_inv_mul,div_le_iff₀ hn,mul_comm (initial _ _ _ x)]
  simpa only [bias,density,div_eq_inv_mul,observe_apply,initial] using
    le_randomLabel (bias_nonneg hm hb hd) x i

end

end Shear

end JabinWang
