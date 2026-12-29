import JabinWang.JFA.JumpGenerator

/-!
# The velocity part of the kinetic operator

Lifting a displacement to space-time by a zero time component identifies
the trace of its Hessian with the specified velocity Laplacian.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped ContDiff

variable {Y ι V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
    {e : OrthonormalBasis (Fin d) ℝ V} {X : Coordinates ι Y V}
    {M τ : ℝ} {ψ : ℝ × Y → ℝ}

def flight (X : Coordinates ι Y V) (ψ : ℝ × Y → ℝ) (z : ℝ × Y) :=
  fderiv ℝ ψ z (1,X.move z.2 0)

def collision (X : Coordinates ι Y V) (e : OrthonormalBasis (Fin d) ℝ V)
    (τ : ℝ) (ψ : ℝ × Y → ℝ) (b : ι → V) (z : ℝ × Y) :=
  fderiv ℝ ψ z (0,vector X b) + τ * laplacianTest X e ψ z

theorem operators (hX : CanonicalFrame X) (e : OrthonormalBasis (Fin d) ℝ V)
    (b : ℝ → Y → ι → V) (τ : ℝ) (ψ : ℝ × Y → ℝ) (z : ℝ × Y) :
    kineticOp X e b τ ψ z = flight X ψ z + collision X e τ ψ (b z.1 z.2) z := by
  have he : ((1:ℝ),X.move z.2 (b z.1 z.2)) = (1,X.move z.2 0) + (0,vector X (b z.1 z.2)) :=
    Prod.ext (add_zero _).symm (vector_move hX _ _)
  rw [kineticOp,he,map_add,add_assoc]
  rfl

theorem laplacian_trace (X : Coordinates ι Y V) (e : OrthonormalBasis (Fin d) ℝ V)
    (hd : ContDiff ℝ ∞ ψ) (z : ℝ × Y) :
    laplacianTest X e ψ z =
      ∑ j, fderiv ℝ (fderiv ℝ ψ) z (0,axis X e j) (0,axis X e j) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ ψ) := hd.fderiv_right (by simp)
  rw [laplacianTest,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let a := ((0:ℝ),X.kick i (e j))
  have h := (hf.differentiable (by simp) z).hasFDerivAt.clm_apply (hasFDerivAt_const a z)
  change fderiv ℝ (fun w => fderiv ℝ ψ w a) z a = fderiv ℝ (fderiv ℝ ψ) z a a
  rw [h.fderiv]
  simp

theorem laplacian_smooth (X : Coordinates ι Y V) (e : OrthonormalBasis (Fin d) ℝ V)
    (hd : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (laplacianTest X e ψ) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    velocityTest_smooth X i _ (velocityTest_smooth X i (e j) hd)

theorem laplacian_compact (X : Coordinates ι Y V) (e : OrthonormalBasis (Fin d) ℝ V)
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) : HasCompactSupport (laplacianTest X e ψ) := by
  apply HasCompactSupport.of_support_subset_isCompact ((hs.fderiv ℝ).fderiv ℝ).isCompact
  intro z hz
  by_contra he
  apply hz
  rw [laplacian_trace X e hd, image_eq_zero_of_notMem_tsupport he]
  simp

theorem collision_error [DecidableEq ι] (hX : CanonicalFrame X)
    (e : OrthonormalBasis (Fin d) ℝ V) (M : ℝ) (hτ : 0 ≤ τ)
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ 1 → ∀ t y b, (∀ i, ‖b i‖ ≤ M) →
      |(𝔼 σ, ψ (t,y + vector X (increment e h (amplitude τ h) b σ))) - ψ (t,y) -
        h * collision X e τ ψ b (t,y)| ≤ C * h * Real.sqrt h := by
  let A := ContinuousLinearMap.inr ℝ ℝ Y
  obtain ⟨C,hC,he⟩ := jump_generator hd hs hτ (Fintype.card ι * M)
    (Fintype.card ι * speed M τ d) (fun j => A (axis X e j))
  refine ⟨C,hC,fun h hh hl t y b hb => ?_⟩
  have hA (z) : ‖A z‖ = ‖z‖ := by simp [A,Prod.norm_def]
  have hr := he h hh hl (t,y) (A (vector X b)) (by rw [hA]; exact vector_bound hX hb)
    (fun σ => by rw [← jump_map,hA]; exact jump_bound e hX hτ hh hl hb σ)
  simp_rw [← jump_map,← vector_jump e hX] at hr
  rw [collision,laplacian_trace X e hd]
  simpa only [A,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero] using hr


end
end JabinWang.JFA.Split
