import JabinWang.JFA.TorusTranslation
import JabinWang.JFA.SobolevWeight

/-!
# Normalized extension of the initial distribution

The localized lift has finite mass at least one. Normalize it on the
whole phase space to use the exponential envelope construction. The
normalizing factor causes only a constant shift of the logarithm
inside the original cell.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {C : TorusCell V} {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T δ θ M : ℝ}

theorem Strong.extension (h : C.Strong dx dv K e q X S σ T δ θ) :
    ∃ p a, Density (dx.prod dv) p ∧ 1 ≤ a ∧
      (∀ z ∈ C.strip, q 0 z = a * p z) ∧ WeightData (dx.prod dv) p := by
  obtain ⟨χ,s,L,w⟩ := C.window
  let f := fun z => q 0 z * χ z
  let a := ∫ z, f z ∂dx.prod dv
  let p := fun z => f z / a
  have ht := left_mem_Icc.mpr h.positive.le
  have hq := h.path.density 0 ht
  have ha : 1 ≤ a := w.mass h.toSobolev 0 ht
  have ha' := zero_lt_one.trans_le ha
  have hp : Density (dx.prod dv) p := by
    refine ⟨(hq.measurable.mul w.smooth.continuous.measurable).div_const _,fun z =>
      div_nonneg (mul_nonneg (hq.nonneg z) (w.value z).1) ha'.le,?_⟩
    unfold p
    rw [integral_div]
    exact div_self ha'.ne'
  refine ⟨p,a,hp,ha,?_,?_⟩
  · intro z hz
    simp only [p,f,w.one z hz,mul_one,mul_div_cancel₀ _ ha'.ne']
  · obtain ⟨A,hA,hu⟩ := w.translation h
    have htr : Translation (dx.prod dv) p (A / a) := by
      intro u
      simp only [p,← sub_div,norm_div,Real.norm_of_nonneg ha'.le]
      rw [integral_div,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hu 0 ht u) ha'.le
    exact htr.weight (div_nonneg hA ha'.le) hp

end
end JabinWang.JFA.TorusCell
