import JabinWang.ShearField
import JabinWang.ShearLaplacian
import JabinWang.CompactParticle

/-!
# Transverse test functions in the Liouville equation
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

abbrev State (N m : ℕ) := Fin N → Cell (m+1)
abbrev Slab (N m : ℕ) := ℝ × State N m
abbrev base (N m : ℕ) := Measure.pi (fun _ : Fin N => torusVolume (m+1))

def observe (i : Fin N) : State N m →L[ℝ] Cell m :=
  ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj j.succ : Cell (m+1) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : State N m →L[ℝ] Cell (m+1))

theorem observe_apply (i : Fin N) (x : State N m) : observe i x = transverse (x i) := rfl

theorem observe_preserving (m : ℕ) (i : Fin N) :
    MeasurePreserving (observe i) (base N m) (torusVolume m) :=
  (transverse_preserving m).comp (measurePreserving_eval (fun _ : Fin N => torusVolume (m+1)) i)

variable {u : Cell m → ℝ}

def lift (i : Fin N) (u : Cell m → ℝ) : State N m → ℝ := u ∘ observe i

theorem lift_test (hu : PeriodicTest u) (i : Fin N) : JointPeriodicTest (lift i u) := by
  obtain ⟨C,hC⟩ := hu.bounded
  exact ⟨hu.1.comp (observe i).contDiff,
    fun z x => hu.2 (fun j => z i j.succ) (observe i x),
    C,fun x => (Real.norm_eq_abs _).symm.trans_le (hC _)⟩

theorem lift_partial (hu : PeriodicTest u) (i k : Fin N) (j : Fin (m+1)) (x : State N m) :
    jointPartial k j (lift i u) x =
      fderiv ℝ u (observe i x) (observe i (Pi.single k (Pi.single j 1))) := by
  exact DFunLike.congr_fun (((hu.1.differentiable (by simp) _).hasFDerivAt.comp x
    (observe i).hasFDerivAt).fderiv) _

theorem lift_other (hu : PeriodicTest u) {i k : Fin N} (hne : k ≠ i) (j : Fin (m+1)) :
    jointPartial k j (lift i u) = fun _ => 0 := by
  funext x
  rw [lift_partial hu,observe_apply i (Pi.single _ _),Pi.single_eq_of_ne hne.symm]
  have hz : transverse (0 : Cell (m+1)) = 0 := rfl
  rw [hz,map_zero]

theorem lift_first (hu : PeriodicTest u) (i k : Fin N) :
    jointPartial k 0 (lift i u) = fun _ => 0 := by
  by_cases h : k = i
  · subst k
    funext x
    have hz : transverse (Pi.single 0 1 : Cell (m+1)) = 0 := by
      ext j
      simp [transverse]
    rw [lift_partial hu,observe_apply i (Pi.single _ _),Pi.single_eq_same,hz,map_zero]
  exact lift_other hu h _

theorem lift_succ (hu : PeriodicTest u) (i : Fin N) (j : Fin m) :
    jointPartial i j.succ (lift i u) = lift i (cellPartial j u) := by
  funext x
  have he : transverse (Pi.single j.succ 1 : Cell (m+1)) = Pi.single j 1 := by
    ext k
    simp [transverse,Pi.single_apply]
  rw [lift_partial hu,observe_apply i (Pi.single _ _),Pi.single_eq_same,he]
  rfl

theorem lap_lift (hu : PeriodicTest u) (i : Fin N) (x : State N m) :
    jointLaplacian (lift i u) x = lap u (observe i x) := by
  change (∑ k, ∑ j, jointPartial k j (jointPartial k j (lift i u)) x) = _
  rw [Finset.sum_eq_single i]
  · rw [Fin.sum_univ_succ,lift_first hu]
    have hz : jointPartial i 0 (fun _ : State N m => 0) x = 0 := by simp [jointPartial]
    rw [hz,zero_add,lap]
    exact Finset.sum_congr rfl fun j _ => by rw [lift_succ hu,lift_succ (hu.partial j)]; rfl
  · intro k _ hk
    exact Finset.sum_eq_zero fun j _ => by rw [lift_other hu hk]; simp [jointPartial]
  simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

theorem field_lift (he : Orthonormal ℝ e) (hu : PeriodicTest u)
    (i k : Fin N) (z : Slab N m) :
    ⟪field e g (z.2 k), (configurationTest e (lift i u)).grad k z⟫ = 0 := by
  change ⟪g (transverse (z.2 k)) • e 0, ∑ j, jointPartial k j (lift i u) z.2 • e j⟫ = 0
  simp [inner_sum,real_inner_smul_left,real_inner_smul_right,orthonormal_iff_ite.mp he,
    lift_first hu]

end

end Shear

end JabinWang
