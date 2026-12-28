import JabinWang.PeriodicEquation
import JabinWang.TangentField
import JabinWang.BoundedKernel

/-!
# Off-diagonal drifts and their configuration divergence
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

/-- The diagonal is removed before differentiation. In particular the
value of the classical divergence at zero is never counted. -/
noncomputable def offRow (u : Cell d → ℝ) (i : Fin N) (x : Config N d) :=
  (∑ l ∈ Finset.univ.erase i, u (x i - x l)) / N

noncomputable def pairDrift (K : Fin d → Cell d → ℝ) (a : Axis N d) :=
  offRow (K a.2) a.1

noncomputable def oneBody (H : Fin d → Cell d → ℝ) (a : Axis N d) (x : Config N d) :=
  H a.2 (x a.1)

noncomputable def smoothDrift (H K : Fin d → Cell d → ℝ) (a : Axis N d) (x : Config N d) :=
  oneBody H a x + pairDrift K a x

theorem relative_test (hu : PeriodicTest u) (i l : Fin N) :
    JointPeriodicTest (fun x : Config N d => u (x i - x l)) := by
  refine joint_of_periodic (hu.1.comp
    ((contDiff_apply ℝ (Cell d) i).sub (contDiff_apply ℝ (Cell d) l))) ?_
  intro a x
  have hv : (x + fun i j => (a i j : ℝ)) i - (x + fun i j => (a i j : ℝ)) l =
      (x i - x l) + fun j => ((a i j - a l j : ℤ) : ℝ) := by
    ext j
    simp only [Pi.add_apply,Pi.sub_apply,Int.cast_sub]
    ring
  dsimp only
  rw [hv,hu.2 (fun j => a i j - a l j)]

theorem relative_partial (hu : PeriodicTest u) (hne : l ≠ i) (j : Fin d) (x : Config N d) :
    jointPartial i j (fun y => u (y i - y l)) x = cellPartial j u (x i - x l) := by
  have hd := (hu.1.differentiable (by simp) (x i - x l)).hasFDerivAt.comp x
    ((hasFDerivAt_apply (𝕜 := ℝ) i x).sub (hasFDerivAt_apply (𝕜 := ℝ) l x))
  rw [jointPartial,show fderiv ℝ (fun y => u (y i - y l)) x = _ from hd.fderiv]
  simp [cellPartial,hne]

theorem row_test (hu : PeriodicTest u) (i : Fin N) : JointPeriodicTest (offRow u i) := by
  refine joint_of_periodic ((ContDiff.sum (s := Finset.univ.erase i)
    fun l _ => (relative_test hu i l).1).div_const (N:ℝ)) ?_
  intro a x
  exact congrArg (· / (N:ℝ)) (Finset.sum_congr rfl fun l _ => (relative_test hu i l).2.1 a x)

theorem row_partial (hu : PeriodicTest u) (i : Fin N) (j : Fin d) (x : Config N d) :
    jointPartial i j (offRow u i) x = offRow (cellPartial j u) i x := by
  have hd (l : Fin N) (_ : l ∈ Finset.univ.erase i) :=
    (relative_test hu i l).1.differentiable (by simp) x
  have hs : JointPeriodicTest (fun y : Config N d =>
      ∑ l ∈ Finset.univ.erase i, u (y i - y l)) :=
    joint_of_periodic (ContDiff.sum fun l _ => (relative_test hu i l).1)
      fun a y => Finset.sum_congr rfl fun l _ => (relative_test hu i l).2.1 a y
  unfold offRow
  simp only [div_eq_mul_inv]
  rw [jointPartial_mul_const hs]
  apply congrArg (· * (N:ℝ)⁻¹)
  rw [jointPartial,fderiv_fun_sum hd,ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun l hl => relative_partial hu (Finset.mem_erase.mp hl).1 j x

theorem pairDrift_test (hK : ∀ j, PeriodicTest (K j)) (a : Axis N d) :
    JointPeriodicTest (pairDrift K a) := row_test (hK a.2) a.1

theorem oneBody_test (hH : ∀ j, PeriodicTest (H j)) (a : Axis N d) :
    JointPeriodicTest (oneBody H a) := (hH a.2).at_label a.1

theorem smoothDrift_test (hH : ∀ j, PeriodicTest (H j)) (hK : ∀ j, PeriodicTest (K j))
    (a : Axis N d) : JointPeriodicTest (smoothDrift H K a) :=
  (oneBody_test hH a).add (pairDrift_test hK a)

theorem divergence_smooth (hH : ∀ j, PeriodicTest (H j)) (hK : ∀ j, PeriodicTest (K j))
    (x : Config N d) :
    divergence (smoothDrift H K) x =
      (∑ i, classicalDivergence H (x i)) + ∑ i, offRow (classicalDivergence K) i x := by
  rw [divergence,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd (j : Fin d) : grad (i,j) (smoothDrift H K (i,j)) x =
      cellPartial j (H j) (x i) + offRow (cellPartial j (K j)) i x := by
    have ha := (oneBody_test hH (i,j)).1.differentiable (by simp) x
    have hb := (pairDrift_test hK (i,j)).1.differentiable (by simp) x
    unfold grad jointPartial smoothDrift
    rw [fderiv_fun_add ha hb,ContinuousLinearMap.add_apply]
    exact congrArg₂ (· + ·) ((hH j).partial_at_label i j x) (row_partial (hK j) i j x)
  simp only [hd,Finset.sum_add_distrib,offRow,classicalDivergence,← Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase i)]

end PeriodicFlow

end JabinWang
