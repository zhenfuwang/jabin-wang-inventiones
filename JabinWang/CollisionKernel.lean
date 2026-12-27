import JabinWang.SkewPotential

/-!
# Collision interactions from sublevel sets

The matrix is multiplied by the indicator of the interaction region
before taking its row divergence. No differentiability of the level
function or regularity of the boundary is needed. A constant matrix
produces a distribution supported on the interface.
-/

namespace JabinWang
open MeasureTheory Set Finset

variable {d : ℕ} {u : Cell d → ℝ} {M : Fin d → Fin d → Cell d → ℝ} {B : ℝ}

noncomputable def collisionMatrix (M : Fin d → Fin d → Cell d → ℝ) (u : Cell d → ℝ)
    (i j : Fin d) : Cell d → ℝ := {x | u x ≤ 0}.indicator (M i j)

noncomputable def collisionKernel (M : Fin d → Fin d → Cell d → ℝ) (u : Cell d → ℝ) :
    KernelDistribution d := potentialKernel (collisionMatrix M u)

theorem SkewOnCell.collision (h : SkewOnCell M) (u : Cell d → ℝ) :
    SkewOnCell (collisionMatrix M u) := by
  intro i j
  filter_upwards [h i j] with x hx
  by_cases hu : u x ≤ 0 <;> simp [collisionMatrix, hu, hx]

theorem collision_divergence (h : SkewOnCell M) (u : Cell d → ℝ) :
    DivergenceFreeKernel (collisionKernel M u) :=
  (potentialKernel_isPotential _).divergenceFree (h.collision u)

theorem collision_size (hu : AEMeasurable u (torusVolume d)) (hB : 0 ≤ B)
    (hm : ∀ i j, AEMeasurable (M i j) (torusVolume d))
    (hb : ∀ i j, ∀ᵐ x ∂torusVolume d, |M i j x| ≤ B) :
    PotentialSize (collisionKernel M u) B := by
  refine (potentialKernel_isPotential _).size_of_ae hB
    (fun i j => (hm i j).indicator₀ (nullMeasurableSet_le hu aemeasurable_const)) ?_
  intro i j
  filter_upwards [hb i j] with x hx
  by_cases hv : u x ≤ 0 <;> simp [collisionMatrix, hv, hx, hB]

theorem collision_norm (hu : AEMeasurable u (torusVolume d)) (ha : SkewOnCell M) (hB : 0 ≤ B)
    (hm : ∀ i j, AEMeasurable (M i j) (torusVolume d))
    (hb : ∀ i j, ∀ᵐ x ∂torusVolume d, |M i j x| ≤ B) :
    kernelNorm (collisionKernel M u) ≤ B :=
  (collision_divergence ha u).norm_eq.trans_le (collision_size hu hB hm hb).norm_le

/-- Continuity of the matrix on the cover suffices for the smooth
matrix case of Section 1.3. Only the values in the cell matter. -/
theorem collision_mem (hu : Integrable u (torusVolume d)) (hm : ∀ i j, Continuous (M i j)) :
    NegSobolev (collisionKernel M u) := by
  let f := fun x => ∑ i, ∑ j, |M i j x|
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Cell d)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 C, collision_size hu.aemeasurable (le_max_left _ _)
    (fun i j => (hm i j).measurable.aemeasurable) ?_⟩
  intro i j
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin d =>
    (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1)))] with x hx
  have hx' : x ∈ Icc (0 : Cell d) 1 :=
    ⟨fun l => (hx l trivial).1, fun l => (hx l trivial).2.le⟩
  have he : |M i j x| ≤ f x :=
    (single_le_sum (f := fun k => |M i k x|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun l => ∑ k, |M l k x|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  exact he.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    ((hC x hx').trans (le_max_right _ _))))

theorem collision_constant_test (A : Fin d → Fin d → ℝ) {φ : Cell d → ℝ} (hφ : PeriodicTest φ)
    (hs : (∀ x ∈ tsupport φ, u x ≤ 0) ∨ (∀ x ∈ tsupport φ, 0 < u x)) (i : Fin d) :
    collisionKernel (fun l m _ => A l m) u i φ = 0 := by
  unfold collisionKernel potentialKernel
  rw [neg_eq_zero]
  apply sum_eq_zero
  intro j _
  have hz (x : Cell d) (hx : x ∉ tsupport φ) : cellPartial j φ x = 0 := by
    rw [cellPartial, fderiv_of_notMem_tsupport ℝ hx]
    rfl
  rcases hs with hs | hs
  · refine (integral_congr_ae (g := fun x => A i j * cellPartial j φ x)
      (ae_of_all _ fun x => ?_)).trans ?_
    · by_cases hx : x ∈ tsupport φ
      · simp [collisionMatrix, hs x hx]
      · simp [hz x hx]
    · rw [integral_const_mul, hφ.integral_partial, mul_zero]
  · refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (ae_of_all _ fun x => ?_)).trans
      (integral_zero _ _)
    by_cases hx : x ∈ tsupport φ
    · simp [collisionMatrix, not_le.mpr (hs x hx)]
    · simp [hz x hx]

end JabinWang
