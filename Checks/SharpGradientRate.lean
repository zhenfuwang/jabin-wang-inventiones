import Checks.SharpGradient
import Checks.SharpChaos
import JabinWang.UniformSobolevRate

/-!
# Matching derivative bounds for a heat flow in a singular shear

Use the same particle family for every marginal order. The lower
constant is positive for every finite positive time horizon.
-/

namespace JabinWang.Checks.SharpHeat
open MeasureTheory Real Set
open scoped ENNReal

variable {N k : ℕ} {t : ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

noncomputable def slope (t : ℝ) := t * π * heatAmplitude 1 t

theorem slope_pos (ht : 0 < t) : 0 < slope t :=
  mul_pos (mul_pos ht Real.pi_pos) (heatAmplitude_pos _ _)

noncomputable def budget (t : ℝ) :=
  4 * fisherRateConstant (fun _ _ => 1) lineKernel t 1 1 (1 / 8) 0 / 1

theorem gradient_bounds (ht : 0 < t)
    (hw : CompactEntropySolution (particles t N) w shearBasis
      (shearField singularProfile) 0 lineKernel 1 t) (hk : 0 < k) (hkN : k ≤ N) :
    let r := fun (_ : ℝ) (_ : Cell 2) => (1 : ℝ)
    let A := √t * √(budget t)
    let U := marginalDerivativeError k w shearBasis r t
    let V := marginalSobolevError k (particles t N) w shearBasis r t
    ENNReal.ofReal (slope t / √N) ≤ U ∧ U ≤ ENNReal.ofReal (A / √N) ∧
      ENNReal.ofReal (slope t * (k / √N)) ≤ V ∧
      V ≤ ENNReal.ofReal ((t * (1 / 2) + A) * (k / √N)) := by
  intro r A U V
  have hn := hk.trans_le hkN
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have heq := (lineKernel_theorem1 one_pos ht zero_lt_one).2.1
  have hF := (singularShear_current 1).1
  have h0 := initial ht.le N hn
  have ha := theorem1_marginal_fisher hn ht one_pos one_pos e lineKernel_mem
    lineKernel_solenoidal.div_mem hF (uniform_reference 2 t) (referenceExponent_mem 2) heq hw
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0)
  have hi : fisherIntegral (particles t N) w shearBasis r t ≤ budget t / N :=
    hw.information_rate (S := 0) hn ht one_pos e lineKernel_mem lineKernel_solenoidal.div_mem
      hF (uniform_reference 2 t) (referenceExponent_mem 2) heq one_pos le_rfl
      (by norm_num) h0 (by simp) (right_mem_Icc.mpr ht.le)
  have hb := (essential_distance hk hkN ht).2
  rw [div_eq_mul_one_div, mul_comm] at hb
  have hu := ha.uniform_rate (exchangeable t N) ht.le hk (by norm_num) hb hi
  let a := Fin.castLEEmb hkN
  have hl := slab_lower ht hn a ha.joint (ha.reference k)
  refine ⟨le_iSup₂_of_le a ⟨0, hk⟩ (hl _), hu.1, ?_, hu.2⟩
  have hl' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl'
  have hq : slope t * (k / √N) = k * (slope t / √N) := by ring
  rw [hq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact le_iSup_of_le a (hl'.trans (le_add_self))

end JabinWang.Checks.SharpHeat
