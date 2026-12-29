import JabinWang.JFA.KineticLaw

/-!
# Algebra of the kinetic phase coordinates

The identities supply the decomposition into velocity directions
needed to compare the flux and second-order forms of the equation.
-/

namespace JabinWang.JFA
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {ι Y V : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Coordinates ι Y V}

structure CanonicalFrame (X : Coordinates ι Y V) : Prop where
  growth : ∀ y b, ‖X.move y b‖ ≤ ‖y‖ + ∑ i, ‖b i‖
  affine : ∀ y (b u : ι → V) (τ : ℝ),
    X.move y (fun i => b i - τ • u i) = X.move y b - τ • ∑ i, X.kick i (u i)
  linear : ∀ i, IsLinearMap ℝ (X.kick i)

theorem frame_single (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    CanonicalFrame (single V) := by
  constructor
  · intro y b
    simp only [single,Prod.norm_def,Fintype.sum_unique]
    exact max_le ((le_max_right _ _).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (by positivity))
  · intro y b u τ
    simp [single]
  · intro i
    exact ⟨fun v w => by simp [single], fun c v => by simp [single]⟩

theorem frame_particles (N : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    CanonicalFrame (particles N V) := by
  constructor
  · intro y b
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    change ‖((y i).2,b i)‖ ≤ _
    rw [Prod.norm_def]
    have hv : ‖(y i).2‖ ≤ ‖y i‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    exact max_le ((hv.trans (norm_le_pi_norm y i)).trans (le_add_of_nonneg_right (by positivity)))
      ((Finset.single_le_sum (f := fun j => ‖b j‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _)))
  · intro y b u τ
    funext i
    simp [particles,Finset.sum_apply]
  · intro i
    constructor
    · intro v w
      funext j
      by_cases h : j = i <;> simp [particles,h]
    · intro c v
      funext j
      by_cases h : j = i <;> simp [particles,h]

namespace CanonicalFrame

variable (h : CanonicalFrame X) {d : ℕ} (e : OrthonormalBasis (Fin d) ℝ V)
include h

theorem resolve (i : ι) (u : V) (L : (ℝ × Y) →L[ℝ] ℝ) :
    (∑ j, ⟪u,e j⟫ * L (0,X.kick i (e j))) = L (0,X.kick i u) := by
  let A : V →ₗ[ℝ] Y := (h.linear i).mk' (X.kick i)
  let B : V →ₗ[ℝ] ℝ := L.toLinearMap.comp ((0 : V →ₗ[ℝ] ℝ).prod A)
  have he := congrArg B (e.sum_repr' u)
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul,real_inner_comm u _] at he
  exact he

theorem directions (y : Y) (b u : ι → V) (τ : ℝ) (L : (ℝ × Y) →L[ℝ] ℝ) :
    L (1,X.move y (fun i => b i - τ • u i)) = L (1,X.move y b) -
      τ * ∑ i, ∑ j, ⟪u i,e j⟫ * L (0,X.kick i (e j)) := by
  have hs : (∑ i, ((0:ℝ), X.kick i (u i))) = (0,∑ i, X.kick i (u i)) := by
    let A : Y →ₗ[ℝ] ℝ × Y := (0 : Y →ₗ[ℝ] ℝ).prod LinearMap.id
    exact (map_sum A (fun i => X.kick i (u i)) Finset.univ).symm
  have he : ((1:ℝ),X.move y (fun i => b i - τ • u i)) =
      ((1:ℝ),X.move y b) - τ • ∑ i, ((0:ℝ), X.kick i (u i)) := by
    rw [h.affine,hs]
    simp
  simp_rw [h.resolve e]
  rw [he,map_sub,map_smul,map_sum,smul_eq_mul]

end CanonicalFrame
end
end JabinWang.JFA
