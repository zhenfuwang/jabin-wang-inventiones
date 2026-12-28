import JabinWang.ShiftedPairing
import JabinWang.ShiftedBalance

/-!
# Applying the quadratic test at one particle site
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

/-- The contribution of a single background density R. -/
def unitCost (R : ℝ) (z : SpaceTime N d) := D.scoreCost z / (R + D.density z)

theorem unitCost_continuous (hR : 0 < R) : Continuous (D.unitCost R) :=
  D.scoreCost_continuous.div (continuous_const.add D.continuous)
    (fun z => (add_pos hR (D.positive z)).ne')

theorem unitCost_integrable (hR : 0 < R) : Integrable (D.unitCost R) (region N d T) :=
  (region_top (D.unitCost_continuous hR).measurable
    (D.unitCost_continuous hR).continuousOn).integrable le_top

theorem unitCost_joint (hR : 0 < R) (s : ℝ) :
    JointPeriodicTest (fun x => D.unitCost R (s,x)) := by
  have ht (l : Axis N d) : JointPeriodicTest (fun x => D.witness.w l (s,x)) :=
    partial_joint (D.joint s) l.1 l.2
  apply joint_of_periodic
  · unfold unitCost scoreCost
    refine (((D.joint s).1.pow 2).add (ContDiff.sum fun l _ => (ht l).1.pow 2)).div
      (contDiff_const.add (D.joint s).1) (fun x => ?_)
    exact (add_pos hR (D.positive (s,x))).ne'
  intro a x
  have he (l) := (ht l).2.1 a x
  simp only [unitCost,scoreCost,he,(D.joint s).2.1 a x]

theorem site_energy (hR : 0 < R) (s : ℝ) (i : Fin N) (x : Config N d) (y : Cell d) :
    energy (fun t => shiftedRoot R (D.density (s,Function.update x i t))) y ≤
      D.unitCost R (s,Function.update x i y) := by
  have ht := joint_update (D.joint s) x i
  refine (shiftedRoot_energy hR ht (fun y => (D.positive _).le) y).trans ?_
  unfold unitCost scoreCost energy lengthSq
  refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (add_pos hR (D.positive _)).le
  simp_rw [joint_update_partial (D.joint s) x i]
  rw [Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun l : Fin N =>
    ∑ j : Fin d, D.witness.w (l,j) (s,Function.update x i y) ^ 2)
    (fun l _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem site_bound (hR : 0 < R) (hk : FormBound k 1) (s : ℝ) (i : Fin N) (x : Config N d) :
    (∫ y, |k y| * D.density (s,Function.update x i y) ∂torusVolume d) ≤
      ∫ y, R * |k y| + D.unitCost R (s,Function.update x i y) ∂torusVolume d := by
  have ht := joint_update (D.joint s) x i
  have hp (y) := (D.positive (s,Function.update x i y)).le
  have hu := (joint_update (D.unitCost_joint hR s) x i).integrable
  rw [integral_add (hk.integrable.abs.const_mul R) hu,integral_const_mul]
  refine (shifted_pairing hR ht hp hk).trans (add_le_add le_rfl ?_)
  exact integral_mono (energy_integrable (shiftedRoot_test hR ht hp)) hu (D.site_energy hR s i x)

end ShiftTrial

end

end Existence

end JabinWang
