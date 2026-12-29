import JabinWang.JFA.SmoothWeight
import JabinWang.JFA.KineticLaw

/-!
# Weights transported by free streaming

Along a kinetic characteristic the derivative of x − t v does not
involve the velocity. This allows tests with no velocity moment.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {W : Phase V → ℝ} {T L β : ℝ}

/-- Inverse free streaming at time t. -/
def foot (u : Point V) : Phase V := (u.2.1 - u.1 • u.2.2,u.2.2)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem foot_smooth : ContDiff ℝ ∞ (foot (V := V)) :=
  (contDiff_snd.fst.sub (contDiff_fst.smul contDiff_snd.snd)).prodMk contDiff_snd.snd

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem foot_derivative (u : Point V) (b : V) :
    fderiv ℝ foot u (1,u.2.2,b) = (-(u.1 • b),b) := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := u)
  have hx := hasFDerivAt_fst.comp u (hasFDerivAt_snd (𝕜 := ℝ) (p := u))
  have hv := hasFDerivAt_snd.comp u (hasFDerivAt_snd (𝕜 := ℝ) (p := u))
  have he := ((hx.sub (ht.smul hv)).prodMk hv).fderiv
  change fderiv ℝ foot u = _ at he
  rw [he]
  simp [sub_eq_add_neg,add_comm]

theorem foot_preserves (dx dv : Measure V) [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
    (s : ℝ) : MeasurePreserving (fun z => foot (s,z)) (dx.prod dv) (dx.prod dv) := by
  let g (v x : V) := x - s • v
  have hgm : Measurable (Function.uncurry g) :=
    measurable_snd.sub (measurable_const.smul measurable_fst)
  have hh : ∀ᵐ v ∂dv, dx.map (g v) = dx :=
    ae_of_all _ fun v => (measurePreserving_sub_right dx (s • v)).map_eq
  have h := (MeasurePreserving.id dv).skew_product hgm hh
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

theorem TailWeight.travel (h : TailWeight (dx.prod dv) W β) (s : ℝ) :
    TailWeight (dx.prod dv) (fun z => W (foot (s,z))) β := by
  have hp := foot_preserves dx dv s
  have hm : Measurable (fun z => Real.exp (-W z)) := h.measurable.neg.exp
  refine ⟨h.measurable.comp hp.measurable,fun _ => h.nonneg _,
    hp.integrable_comp_of_integrable h.integrable,?_⟩
  rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable,hp.map_eq]
  exact h.mass

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem foot_bound {u : Point V} (ht : u.1 ∈ Icc 0 T) (b : V) :
    ‖fderiv ℝ foot u (1,u.2.2,b)‖ ≤ (1+T) * ‖b‖ := by
  rw [foot_derivative,Prod.norm_def,norm_neg,norm_smul,Real.norm_of_nonneg ht.1]
  exact max_le (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (norm_nonneg _))
    (le_mul_of_one_le_left (norm_nonneg _) (by linarith [ht.1, ht.2]))

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem SmoothWeight.motion {m : Measure (Phase V)} (h : SmoothWeight m W L β)
    {u : Point V} (ht : u.1 ∈ Icc 0 T) (b : V) :
    ‖fderiv ℝ (W ∘ foot) u (1,u.2.2,b)‖ ≤ L * (1+T) * ‖b‖ := by
  rw [fderiv_comp _ (h.smooth.differentiable (by simp) _)
    (foot_smooth.differentiable (by simp) _),ContinuousLinearMap.comp_apply,mul_assoc]
  exact (h.derivative _ _).trans (mul_le_mul_of_nonneg_left (foot_bound ht b) h.constant)

end
end JabinWang.JFA
