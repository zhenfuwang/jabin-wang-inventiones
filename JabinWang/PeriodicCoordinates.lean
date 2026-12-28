import JabinWang.ConfigurationCalculus
import JabinWang.PairTestLaw

/-!
# Smooth tests depending on a subset of the spatial coordinates
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d} {u v : Config N m → ℝ}
  {ε : ℝ} {i : Fin N} {j : Fin d}

/-- Keep the same ordered list of spatial coordinates for every particle. -/
def project (c : Fin m ↪ Fin d) (x : Config N d) : Config N m :=
  fun i j => x i (c j)

def Retained (c : Fin m ↪ Fin d) (φ : Config N d → ℝ) : Prop :=
  ∀ x y, project c x = project c y → φ x = φ y

theorem project_measure (c : Fin m ↪ Fin d) :
    MeasurePreserving (project (N := N) c) (base N d) (base N m) := by
  letI : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  have hm : MeasurePreserving (fun x : Cell d => x ∘ c) (torusVolume d) (torusVolume m) := by
    rw [torusVolume, torusVolume, volume_pi, volume_pi, Measure.restrict_pi_pi,
      Measure.restrict_pi_pi]
    exact measurePreserving_projection (volume.restrict (Ico (0 : ℝ) 1)) c
  exact measurePreserving_pi (fun _ : Fin N => torusVolume d) (fun _ => torusVolume m)
    (f := fun _ x => x ∘ c) (fun _ => hm)

theorem project_test (c : Fin m ↪ Fin d) (hu : JointPeriodicTest u) :
    JointPeriodicTest (fun x => u (project c x)) := by
  have h : ContDiff ℝ ∞ (project (N := N) c) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      (contDiff_apply ℝ ℝ (c j)).comp (contDiff_apply ℝ (Cell d) i)
  exact joint_of_periodic (hu.1.comp h) fun a x => hu.2.1 (fun i j => a i (c j)) (project c x)

theorem project_retained (c : Fin m ↪ Fin d) (u : Config N m → ℝ) :
    Retained c (fun x => u (project c x)) := fun _ _ he => congrArg u he

open scoped Classical in
noncomputable def fill (c : Fin m ↪ Fin d) (x : Config N m) : Config N d :=
  fun i j => if h : j ∈ range c then x i (Classical.choose h) else 0

theorem project_fill (c : Fin m ↪ Fin d) (x : Config N m) :
    project c (fill c x) = x := by
  funext i j
  have h : c j ∈ range c := ⟨j,rfl⟩
  simp only [project,fill,dif_pos h,c.injective (Classical.choose_spec h)]

open scoped Classical in
theorem fill_test (c : Fin m ↪ Fin d) (hf : JointPeriodicTest φ) :
    JointPeriodicTest (fun x => φ (fill c x)) := by
  have h : ContDiff ℝ ∞ (fill (N := N) c) := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    by_cases hj : j ∈ range c
    · simp only [fill,dif_pos hj]
      exact (contDiff_apply ℝ ℝ (Classical.choose hj)).comp (contDiff_apply ℝ (Cell m) i)
    · simp only [fill,dif_neg hj]
      exact contDiff_const
  refine joint_of_periodic (hf.1.comp h) fun a x => ?_
  let z : Fin N → Fin d → ℤ := fun i j => if h : j ∈ range c then a i (Classical.choose h) else 0
  have he : fill c (x + fun i j => (a i j : ℝ)) = fill c x + fun i j => (z i j : ℝ) := by
    funext i j
    by_cases hj : j ∈ range c
    · simp only [fill,z,Pi.add_apply,dif_pos hj]
    · simp only [fill,z,Pi.add_apply,dif_neg hj,Int.cast_zero,add_zero]
  exact (congrArg φ he).trans (hf.2.1 z (fill c x))

theorem Retained.factor (h : Retained c φ) (x : Config N d) : φ (fill c (project c x)) = φ x :=
  h _ _ (project_fill c _)

theorem Retained.derivative (h : Retained c φ) (a : Axis N d) : Retained c (grad a φ) := by
  intro x y he
  have hz : (fun z => φ (z + (x-y))) = φ := by
    funext z
    apply h
    change project c z + (project c x - project c y) = project c z
    rw [he,sub_self,add_zero]
  have hg := grad_shift φ (x-y) a
  rw [hz] at hg
  simpa only [add_sub_cancel] using (congrFun hg y).symm

theorem Retained.zero (h : Retained c φ) (hf : JointPeriodicTest φ)
    (hj : j ∉ range c) (i : Fin N) (x : Config N d) : jointPartial i j φ x = 0 := by
  let v : Config N d := Pi.single i (Pi.single j 1)
  have hc : (fun s : ℝ => φ (x + s • v)) = fun _ => φ x := by
    funext s
    apply h
    funext l r
    have hr : c r ≠ j := fun he => hj ⟨r,he⟩
    by_cases hl : l = i <;> simp [project,v,hl,hr]
  have hv : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hu : HasDerivAt (fun s : ℝ => φ (x + s • v)) (jointPartial i j φ x) 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero] using
      (hf.1.differentiable (by simp) (x + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hv
  rw [hc] at hu
  exact hu.unique (hasDerivAt_const _ _)

end PeriodicFlow

end JabinWang
