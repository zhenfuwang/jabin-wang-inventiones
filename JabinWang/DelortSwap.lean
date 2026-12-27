import JabinWang.InviscidJoint
import JabinWang.TorusSlope
import JabinWang.JointProjection

/-!
# Swapping two labels in a smooth particle test

The two configurations can be made close by a lattice translation.
A uniform derivative estimate gives the single torus distance which
cancels the inverse-distance singularity, including across a cell face.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ContDiff

variable {N d : ℕ} {φ : ℝ × (Fin N → Cell d) → ℝ}

theorem swap_dist (x : Fin N → Cell d) (i l : Fin N) :
    ∃ a : Fin N → Fin d → ℤ,
      dist x (x ∘ Equiv.swap i l + fun k j => (a k j : ℝ)) ≤ ‖torusPoint (x i - x l)‖ := by
  choose b hb using fun k => torus_nearest (x k) (x (Equiv.swap i l k))
  refine ⟨b, (dist_pi_le_iff (norm_nonneg _)).mpr fun k => (hb k).trans ?_⟩
  by_cases h : k = i
  · simp [h]
  by_cases h' : k = l
  · rw [h', Equiv.swap_apply_right]
    have he : torusPoint (x l - x i) = -torusPoint (x i - x l) := by
      rw [← neg_sub]
      funext j
      simp [torusPoint]
    rw [he, norm_neg]
  rw [Equiv.swap_apply_of_ne_of_ne h h', sub_self]
  have hz : torusPoint (0 : Cell d) = 0 := by ext; simp [torusPoint]
  rw [hz, norm_zero]
  exact norm_nonneg _

private theorem derivative_bound (h : MovingConfiguration φ) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℝ × (Fin N → Cell d), z.1 ∈ Icc 0 t → ‖fderiv ℝ φ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t) |>.prod
    (isCompact_Icc (a := (0 : Fin N → Cell d)) (b := 1))).exists_bound_of_continuousOn
      (h.smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨|C|, abs_nonneg _, fun z hz => ?_⟩
  let y := fun i j => Int.fract (z.2 i j)
  let a := fun i j => ⌊z.2 i j⌋
  let v : ℝ × (Fin N → Cell d) := (0, fun i j => (a i j : ℝ))
  have hy : y ∈ Icc (0 : Fin N → Cell d) 1 :=
    ⟨fun _ _ => Int.fract_nonneg _, fun _ _ => (Int.fract_lt_one _).le⟩
  have he : (fun w => φ (w + v)) = φ := by
    funext ⟨s,x⟩
    change φ (s + 0, x + fun i j => (a i j : ℝ)) = φ (s, x)
    rw [add_zero]
    exact h.periodic s a x
  have hx : (z.1, y) + v = z := by
    refine Prod.ext (add_zero _) ?_
    funext i j
    exact sub_add_cancel (z.2 i j) ↑⌊z.2 i j⌋
  have hf : fderiv ℝ φ z = fderiv ℝ φ (z.1, y) := by
    calc
      _ = fderiv ℝ φ ((z.1, y) + v) := congrArg (fderiv ℝ φ) hx.symm
      _ = _ := by rw [← fderiv_comp_add_right, he]
  rw [hf]
  exact (hC (z.1, y) ⟨hz, hy⟩).trans (le_abs_self _)

theorem swap_bound (h : MovingConfiguration φ) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ Icc 0 t, ∀ (x : Fin N → Cell d) i l,
      |φ (q, x) - φ (q, x ∘ Equiv.swap i l)| ≤ C * ‖torusPoint (x i - x l)‖ := by
  obtain ⟨C, hC, hb⟩ := derivative_bound h t
  refine ⟨C, hC, fun q hq x i l => ?_⟩
  obtain ⟨a, ha⟩ := swap_dist x i l
  let y := x ∘ Equiv.swap i l + fun k j => (a k j : ℝ)
  have he : φ (q, y) = φ (q, x ∘ Equiv.swap i l) := h.periodic q a _
  have hc : Convex ℝ (Icc (0 : ℝ) t ×ˢ (Set.univ : Set (Fin N → Cell d))) :=
    (convex_Icc _ _).prod convex_univ
  have hu := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.smooth.differentiable (by simp) z) (fun z hz => hb z hz.1)
    (show (q, y) ∈ _ from ⟨hq, mem_univ _⟩) (show (q, x) ∈ _ from ⟨hq, mem_univ _⟩)
  have hd : ‖(q, x) - (q, y)‖ = dist x y := by
    rw [← dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  rw [he, hd, Real.norm_eq_abs] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left ha hC)

noncomputable def particlePartial (φ : ℝ × (Fin N → Cell d) → ℝ)
    (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) :=
  jointPartial i j (fun x => φ (z.1, x)) z.2

theorem moving_partial (h : MovingConfiguration φ) (i j) :
    MovingConfiguration (particlePartial φ i j) :=
  ⟨smooth_moving_partial h.smooth i j, fun q => (partial_joint (h.slice q) i j).2.1⟩

theorem InvariantTest.partial_swap (h : InvariantTest φ) (hφ : MovingConfiguration φ)
    (q : ℝ) (x : Fin N → Cell d) (i l : Fin N) (j : Fin d) :
    particlePartial φ i j (q, x ∘ Equiv.swap i l) = particlePartial φ l j (q, x) := by
  have hu := (hφ.slice q).project_partial (Equiv.swap i l).toEmbedding i j x
  have he : (fun y => φ (q, y ∘ Equiv.swap i l)) = (fun y => φ (q, y)) :=
    funext fun y => h q y _
  simp only [Equiv.toEmbedding_apply, Equiv.swap_apply_left] at hu
  erw [he] at hu
  exact hu.symm

end JabinWang.Inviscid
