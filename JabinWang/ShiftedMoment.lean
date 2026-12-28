import JabinWang.ShiftedSite
import JabinWang.ExistenceSystem
import JabinWang.ExistenceLaw

/-!
# Moment bounds for the trial on the full space and time slab
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {N d : ℕ} {T s : ℝ}

namespace ShiftTrial

variable (D : ShiftTrial N d T)

open EnergyTest

variable {k : Cell d → ℝ}

theorem site_integral (hR : 0 < R) (hk : FormBound k 1) (s : ℝ) (i : Fin N) :
    (∫ x, D.density (s,x) * |k (x i)| ∂base N d) ≤
      R * (∫ y, |k y| ∂torusVolume d) + ∫ x, D.unitCost R (s,x) ∂base N d := by
  have hi : Integrable (fun x : Config N d => |k (x i)|) (base N d) :=
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).integrable_comp_of_integrable
      hk.integrable.abs
  have h₁ : Integrable (fun x => |k (x i)| * D.density (s,x)) (base N d) :=
    hi.mul_of_top_left (spatial_top (D.joint s))
  have h₂ := spatial_integrable (D.unitCost_joint hR s)
  let c := R * ∫ y, |k y| ∂torusVolume d
  have hg : Integrable (fun x => c + D.unitCost R (s,x)) (base N d) :=
    (integrable_const c).add h₂
  simp_rw [mul_comm (D.density (s,_))]
  have hzero : c = ∫ _ : Config N d, c ∂base N d := by simp
  refine le_trans (integral_le_of_update (torusVolume d) i h₁ hg (fun x => ?_)) ?_
  swap
  · rw [integral_add (integrable_const c) h₂,← hzero]
  simp only [Function.update_self]
  have hu := (joint_update (D.unitCost_joint hR s) x i).integrable
  refine (D.site_bound hR hk s i x).trans_eq ?_
  rw [integral_add (hk.integrable.abs.const_mul R) hu,integral_const_mul,
    integral_add (integrable_const c) hu]
  simp [c]

theorem moment (hT : 0 ≤ T) (hR : 0 < R) (hk : FormBound k 1)
    (hb : MemLp k ⊤ (torusVolume d)) (i : Fin N) :
    (∫ z, D.witness.p z * |k (z.2 i)| ∂region N d T) -
      R * T * (∫ y, |k y| ∂torusVolume d) ≤ ∫ z, D.unitCost R z ∂region N d T := by
  let c := R * ∫ y, |k y| ∂torusVolume d
  have hi : Integrable (fun z => D.density z * |k (z.2 i)|) (region N d T) :=
    D.witness.mass.mul_of_top_left (lift_top hb.norm i)
  have hu := D.unitCost_integrable hR
  have hj : Integrable (fun _ => c) (volume.restrict (Ioc 0 T)) := integrable_const c
  rw [sub_le_iff_le_add',show D.witness.p = D.density by rfl,integral_prod _ hi,integral_prod _ hu]
  have hc : R * T * (∫ y, |k y| ∂torusVolume d) = ∫ _ in Ioc 0 T, c := by
    simp [c,integral_const,Real.volume_real_Ioc,hT,mul_left_comm R T,mul_assoc]
  rw [hc,← integral_add hj hu.integral_prod_left]
  exact integral_mono hi.integral_prod_left (hj.add hu.integral_prod_left)
    fun s => D.site_integral hR hk s i

theorem cost_sum :
    (∫ z, D.shiftedCost z ∂region N d T) =
    ∑ i, D.M.c i * (∫ z, D.unitCost (D.M.R i) z ∂region N d T) := by
  have he (z) : D.shiftedCost z = ∑ i, D.M.c i * D.unitCost (D.M.R i) z := by
    simp only [shiftedCost,ShiftMix.curvature,Finset.sum_mul,mul_assoc,one_div,inv_mul_eq_div,
      unitCost]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ =>
    (D.unitCost_integrable (D.M.positive i)).const_mul (D.M.c i))]
  simp only [integral_const_mul]

end ShiftTrial

end

end Existence

end JabinWang
