import Checks.ConstrainedCost
import Checks.LacunaryLine

/-!
# The spin is centered under the nonuniform initial law
-/

namespace JabinWang.Checks.Parity
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N k : ℕ} {r : Cell 2 → ℝ} {T t : ℝ}

noncomputable def base := Lacunary.density 1 0

theorem base_pos (x : Cell 2) : 0 < base x :=
  (by norm_num : (0:ℝ) < 1/2).trans_le (Lacunary.limits zero_le_one 0 x).1

theorem base_mass : (∫ x, base x ∂torusVolume 2) = 1 := Lacunary.mass zero_le_one 0

theorem base_integrable : Integrable base (torusVolume 2) := by
  by_contra h
  exact (base_mass.trans_ne one_ne_zero) (integral_undef h)

theorem base_centered : (∫ x, spin x * base x ∂torusVolume 2) = 0 := by
  let m := (volume : Measure ℝ).restrict (Ico 0 1)
  haveI : IsProbabilityMeasure m := ⟨by simp [m]⟩
  have hm : torusVolume 2 = Measure.pi (fun _ : Fin 2 => m) :=
    Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ)) (fun _ => Ico 0 1)
  let L := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hp := (measurePreserving_finTwoArrow m).symm MeasurableEquiv.finTwoArrow
  let g := fun x => spin x * base x
  have hi := spin_integrable base_integrable
  rw [hm] at hi ⊢
  have hf := hp.integrable_comp_of_integrable hi
  rw [← hp.integral_comp' g]
  change (∫ z, (g ∘ L.symm) z ∂m.prod m) = _
  rw [integral_prod_symm _ hf]
  have he (y : ℝ) : (∫ x, (g ∘ L.symm) (x,y) ∂m) = 0 := by
    have ha (x) : base (L.symm (x,y)) = base (L.symm (0,y)) :=
      Lacunary.vertical rfl _ _
    have hs (x) : spin (L.symm (x,y)) = spin (L.symm (x,0)) := by
      simp [spin, half, Set.indicator, L]
    simp only [Function.comp_apply, g, ha, hs]
    rw [integral_mul_const]
    have h₀ : (∫ x, spin (L.symm (x,0)) ∂m) = 0 := by
      let A := Ico (0:ℝ) (1/2)
      have hid (x : ℝ) : spin (L.symm (x,0)) = 2 * A.indicator (fun _ => (1:ℝ)) x - 1 := by
        simp [spin, half, Set.indicator, L, A]
      have hm' : MeasurableSet A := measurableSet_Ico
      have hi' : Integrable (A.indicator fun _ => (1:ℝ)) m := (integrable_const _).indicator hm'
      have hv : m.real A = 1/2 := by
        rw [Measure.real, Measure.restrict_apply hm',
          inter_eq_self_of_subset_left (Ico_subset_Ico_right (by norm_num : (1:ℝ)/2 ≤ 1)),
          Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num), sub_zero]
      simp_rw [hid]
      rw [integral_sub (hi'.const_mul _) (integrable_const _), integral_const_mul,
        integral_indicator hm', setIntegral_const, hv]
      norm_num
    rw [h₀, zero_mul]
  exact (integral_congr_ae (ae_of_all m he)).trans (integral_zero _ _)

end JabinWang.Checks.Parity
