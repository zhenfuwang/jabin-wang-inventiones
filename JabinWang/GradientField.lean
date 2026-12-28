import JabinWang.ReferenceSobolevClosed
import JabinWang.MorreyContinuous
import JabinWang.MorreyPeriod

/-!
# The common Morrey estimate for all gradient components
-/

namespace JabinWang

open MeasureTheory Filter Set SobolevTrace
open scoped ENNReal Topology RealInnerProductSpace

namespace ContinuousGradient

variable {d : ℕ} {p : ℝ≥0∞} {M L T c s : ℝ} {v r : ℝ → Cell d → ℝ}
  {u w : Cell d → ℝ}

variable {j : Fin d}

open Morrey Metric

noncomputable def fields (v : ℝ → Cell d → ℝ) :=
  kernelFields 0 0 (canonicalGrad v) (canonicalHess v)

noncomputable def majorant (v : ℝ → Cell d → ℝ) (s : ℝ) :=
  hessianSum (fields v s)

theorem cell (h : CellLpAt u ((d + 1 : ℕ) : ℝ≥0∞) M) : CellLp u M :=
  ⟨h.measurable, h.periodic, h.mem, h.bound⟩

theorem cell_majorant (hM : 0 ≤ M) (h : Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M) :
    CellLp (majorant v s) ((d * d : ℕ) * M) :=
  cell (CellLpAt.hessian (D := fields v s) (by simp) hM h.hessian)

theorem weak_field (hM : 0 ≤ M) (h : Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M)
    (j : Fin d) : WeakField (canonicalGrad v s j) (majorant v s) := by
  have ha := cell_majorant hM h
  have hg := cell (h.gradient j)
  refine ⟨hg.local, periodic_locallyIntegrable (fun b x => ?_) ha.power.1, fun i => ?_⟩
  · simp only [ha.periodic b x]
  let k := finProdFinEquiv (j,i)
  have hh := cell (h.hessian k)
  have hweak : TorusPartial (canonicalGrad v s j) (canonicalHess v s k) i := by
    simpa only [k, Equiv.symm_apply_apply] using h.second k
  refine ⟨_, hweak.weak_L1 hg.periodic hg.first.1 hh.periodic hh.first.1, hh.local,
    ae_of_all _ fun x => ?_⟩
  exact (Finset.single_le_sum (f := fun l => |canonicalHess v s l x|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans (le_abs_self (majorant v s x))

/-- A single radius-one ball contains the fundamental cell. The cost on
its fourfold enlargement is bounded by a fixed multiple of the cell cost. -/
noncomputable def scale (d : ℕ) (M : ℝ) : ℝ :=
  max 1 (11 ^ d * ((d * d : ℕ) * M) ^ (d + 1))

theorem scale_pos (d : ℕ) (M : ℝ) : 0 < scale d M :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem cost (hM : 0 ≤ M) (h : Bounds v s ((d + 1 : ℕ) : ℝ≥0∞) M) :
    localCost (majorant v s) 0 0 ≤ scale d M ^ (d + 1) * radius d 0 ^ d := by
  have ha := cell_majorant hM h
  let f := fun x => |majorant v s x| ^ (d + 1)
  have hp (b : Fin d → ℤ) : Function.Periodic f (fun j => (b j : ℝ)) :=
    fun x => by simp only [f, ha.periodic b x]
  have hn (x) : 0 ≤ f x := by unfold f; positivity
  rw [localCost, radius_zero, mul_one, one_pow, mul_one]
  have hi := (periodic_locallyIntegrable hp ha.power.1).integrableOn_isCompact
    (isCompact_closedBall (0 : Cell d) 5)
  refine (setIntegral_mono_set hi (ae_of_all _ hn) (ae_of_all _ fun _ hx =>
    closedBall_subset_closedBall (by norm_num : (4 : ℝ) ≤ 5) hx)).trans ?_
  refine (enlarged_cost hp ha.power.1 hn).trans ?_
  exact (mul_le_mul_of_nonneg_left ha.power.2 (by positivity : (0:ℝ) ≤ 11^d)).trans
    ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero d)))

end ContinuousGradient

end JabinWang
