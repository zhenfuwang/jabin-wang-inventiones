import JabinWang.JFA.FluxRule
import JabinWang.JFA.WeakComparison

/-!
# Converting the second-order equation to the entropy flux formulation

The conversion uses the definition of the weak velocity derivative on
slices. The compact tests are arbitrary in all particle coordinates.
-/

namespace JabinWang.JFA
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {ι Y V : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Coordinates ι Y V}
  {p : ℝ → Y → ℝ} {U b : ℝ → Y → ι → V} {τ T t M : ℝ}
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {m : Measure Y} [SigmaFinite m]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [BorelSpace Y] [FiniteDimensional ℝ Y] [SigmaFinite m] in
theorem CanonicalFrame.integral_eq (hx : CanonicalFrame X) (hτ : 0 ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ V)
    (hu : 0 < τ → ∀ i a, WeakRule m p T (fun _ => (0,X.kick i a))
      (fun w => ⟪U w.1 w.2 i,a⟫) 0)
    {ψ : ℝ × Y → ℝ} (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (ht : t ∈ Icc 0 T)
    (hi : Integrable (weakOp (X.velocity b U τ) (fun _ => 0) ψ) (flow m p t)) :
    (∫ w, kineticOp X e b τ ψ w ∂flow m p t) =
      ∫ w, weakOp (X.velocity b U τ) (fun _ => 0) ψ w ∂flow m p t := by
  let F (i : ι) (j : Fin d) := scoreOp X U i (e j) (velocityTest X i (e j) ψ)
  simp_rw [hx.kineticOp_eq e b U τ]
  rcases hτ.eq_or_lt with hz|htau
  · simp [← hz]
  have hj (i j) : Integrable (F i j) (flow m p t) ∧ (∫ w, F i j w ∂flow m p t) = 0 := by
    obtain ⟨hi',he⟩ := (hu htau i (e j)).tests _
      (velocityTest_smooth X i (e j) hd) (velocityTest_compact X i (e j) hs) t ht
    rw [zero_mul] at he
    exact ⟨hi',he.symm⟩
  have hk (i) := integrable_finset_sum Finset.univ (fun j _ => (hj i j).1)
  have hl := integrable_finset_sum Finset.univ fun i _ => hk i
  rw [integral_add hi (hl.const_mul τ),integral_const_mul,integral_finset_sum _ (fun i _ => hk i)]
  have he (i) : (∫ w, ∑ j, F i j w ∂flow m p t) = 0 := by
    rw [integral_finset_sum _ (fun j _ => (hj i j).1)]
    exact Finset.sum_eq_zero fun j _ => (hj i j).2
  simp_rw [he]
  simp

/-- Recover the compact first-order identities from the original equation. -/
theorem KineticPDE.law {B : Boundary Y} (he : KineticPDE X m e p b τ T B) (hx : CanonicalFrame X)
    (hp : DensityPath m p T) (hu : FluxScore X m p U τ T)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hτ : 0 ≤ τ)
    (hb : ∀ i, Measurable (fun w : ℝ × Y => b w.1 w.2 i))
    (hc : ∀ s ∈ Icc 0 T, ∀ y i, ‖b s y i‖ ≤ M)
    (hf : PathIntegrable (laws m p) (fisher τ U) T) : KineticLaw X m p b U τ T B := by
  have hg := hu.growth hx hp hT hM hτ hb hc hf
  have hr := fun htau => hu.rule hp htau hf
  refine ⟨hp,hb,hu.measurable,⟨hg,?_⟩,hr⟩
  intro ψ hd hs hG t ht
  have hi : Integrable (weakOp (X.velocity b U τ) (fun _ => 0) ψ) (flow m p t) := by
    unfold weakOp
    simp only [zero_mul,add_zero]
    exact compact_direction (hu.velocity hb) (hg.mono_measure (flow_mono m p ht.2)) hd hs
  exact ⟨hi,(one_mul _).trans ((he ψ hd hs hG t ht).trans (hx.integral_eq hτ e hr hd hs ht hi))⟩

omit [BorelSpace V] [FiniteDimensional ℝ V] [BorelSpace Y] [FiniteDimensional ℝ Y]
  [SigmaFinite m] in
theorem KineticLaw.pde {B : Boundary Y} (h : KineticLaw X m p b U τ T B) (hx : CanonicalFrame X)
    (e : OrthonormalBasis (Fin d) ℝ V) (hτ : 0 ≤ τ) : KineticPDE X m e p b τ T B := by
  intro ψ hd hs hG t ht
  obtain ⟨hi,he⟩ := h.transport.selected ψ hd hs hG t ht
  rw [one_mul] at he
  exact he.trans (hx.integral_eq hτ e h.score hd hs ht hi).symm

end
end JabinWang.JFA
