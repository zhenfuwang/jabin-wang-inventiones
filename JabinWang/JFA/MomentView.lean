import JabinWang.JFA.MomentGenerator

/-!
# Projections allowed in the phase moment test

For a periodic position variable use the velocity part of a phase
point. For unrestricted position use the identity. Both choices
preserve every velocity kick and the streaming contribution to the
derivative of the squared radius at the projected point.
-/

namespace JabinWang.JFA
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {X : Coordinates ι Y V} {D : Boundary Y} {F : Phase V →L[ℝ] Phase V}
  {k C : ℝ} {d : ℕ}

def withTime (F : Phase V →L[ℝ] Phase V) : Point V →L[ℝ] Point V :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap F

structure MomentView (X : Coordinates ι Y V) (D : Boundary Y)
    (F : Phase V →L[ℝ] Phase V) : Prop where
  kick : ∀ v, F (0,v) = (0,v)
  speed : ∀ z, (F z).2 = z.2
  stream : ∀ z b, ⟪(F z).1,(F (z.2,b)).1⟫ = ⟪(F z).1,z.2⟫
  glued : ∀ (φ : Point V → ℝ) i, D.Glued ((φ ∘ withTime F) ∘ X.view i)

theorem MomentView.full (X : Coordinates ι Y V) :
    MomentView X (.free Y) (ContinuousLinearMap.id ℝ (Phase V)) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => Boundary.free_glued _⟩

namespace MomentView
variable (h : MomentView X D F)
include h

theorem divergence (e : OrthonormalBasis (Fin d) ℝ V) {G : Point V → V}
    (hg : ContDiff ℝ ∞ G) (u : Point V) :
    divV e (G ∘ withTime F) u = divV e G (withTime F u) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  let g := fun z => ⟪e j,G z⟫
  have hd : ContDiff ℝ ∞ g := contDiff_const.inner ℝ hg
  change fderiv ℝ (g ∘ withTime F) u (0,0,e j) = _
  rw [((hd.differentiable (by simp) _).hasFDerivAt.comp u (withTime F).hasFDerivAt).fderiv]
  change fderiv ℝ g _ (0,F (0,e j)) = _
  rw [h.kick]

theorem cancellation (n : ℕ) (e : OrthonormalBasis (Fin d) ℝ V) (a U : ℝ → Y → ι → V)
    (τ : ℝ) (i : ι) (w : ℝ × Y) :
    material X a U τ i (momentTest n k C ∘ withTime F) w -
      τ * byParts X U i e (momentVector n k C ∘ withTime F) w =
      discounted d n k τ C (withTime F (X.view i w)) (a w.1 w.2 i) := by
  rw [material,byParts,(((momentTest_smooth n k C).differentiable (by simp) _).hasFDerivAt.comp
    _ (withTime F).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,momentTest_derivative,
    h.divergence e (momentVector_smooth n k C),divV_momentVector]
  have he (u : Point V) : withTime F u = (u.1,F u.2) := rfl
  have hz : (X.site w.2 i).2 = (X.view i w).2.2 := rfl
  simp only [Function.comp_apply,he,hz,momentVector,discounted,generator,radTime,h.stream,h.speed,
    real_inner_smul_right,inner_sub_right,real_inner_comm (U w.1 w.2 i)]
  ring

end MomentView
end
end JabinWang.JFA
