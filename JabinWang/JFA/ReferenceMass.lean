import JabinWang.JFA.ReferenceGradients
import JabinWang.JFA.EndpointInterpolation

/-!
# Uniform Sobolev estimates at every time
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
    {ν : Measure (Phase V)} {X G : Phase V → V}
open scoped RealInnerProductSpace
variable (h : EnergyPath μ W p q τ T L A δ θ)

namespace EnergyPath
include h

theorem mass_at (t : ℝ) (ht : t ∈ Icc 0 T) :
    Integrable (fun z => positionGradient q (t,z)) μ ∧
    Integrable (fun z => velocityGradient q (velocityScore q) (t,z)) μ ∧
    (∫ z, ‖positionGradient q (t,z)‖ ∂μ) +
      (∫ z, ‖velocityGradient q (velocityScore q) (t,z)‖ ∂μ) ≤ θ / δ := by
  have he := (h.energy t ht).gradient (h.regular t).toDensity
  have hi : Integrable (fun z => positionGradient q (t,z)) μ := by
    refine he.1.mono' (h.position_measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans_eq (h.sum_norm _ _)
  have hj : Integrable (fun z => velocityGradient q (velocityScore q) (t,z)) μ := by
    have hm : Measurable (velocityGradient q (velocityScore q)) :=
      h.path.measurable.smul h.score_measurable
    refine he.1.mono' (hm.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans_eq (h.sum_norm _ _)
  refine ⟨hi,hj,?_⟩
  rw [← integral_add hi.norm hj.norm]
  simp only [h.sum_norm]
  exact he.2

omit [BorelSpace V] [FiniteDimensional ℝ V] in
theorem scale : 0 < δ ∧ 1 ≤ θ := by
  have he := h.energy 0 (left_mem_Icc.mpr h.positive.le)
  exact ⟨he.positive,he.one_le (h.regular 0).toDensity⟩

theorem mass : GradientMass μ q (positionGradient q) (velocityScore q) T :=
  ⟨θ/δ,div_nonneg (zero_le_one.trans h.scale.2) h.scale.1.le,
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => h.mass_at t ht⟩

theorem all_exponents :
    ∃ B ≥ 0, UniformLp μ q T B ∧
      UniformLp μ (fun t z => positionGradient q (t,z)) T B ∧
      UniformLp μ (fun t z => velocityGradient q (velocityScore q) (t,z)) T B := by
  obtain ⟨C,hC,hb⟩ := h.uniform
  let B := max C (max 1 (θ / δ))
  have h1 : 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : θ / δ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have h3 : C ≤ B := le_max_left _ _
  refine ⟨B,hC.trans h3,uniform_lp_of_endpoints ?_,uniform_lp_of_endpoints ?_,
    uniform_lp_of_endpoints ?_⟩
  · intro t ht
    refine ⟨(h.regular t).integrable,?_,ae_of_all _ fun z => ?_⟩
    · simp only [Real.norm_of_nonneg ((h.regular t).nonneg _),(h.regular t).mass]
      exact h1
    · rw [Real.norm_of_nonneg ((h.regular t).nonneg z)]
      exact (hb (t,z)).1.trans h3
  · intro t ht
    obtain ⟨hi,_,hr⟩ := h.mass_at t ht
    exact ⟨hi,(le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)).trans
      (hr.trans h2),ae_of_all _ fun z => (hb (t,z)).2.1.trans h3⟩
  · intro t ht
    obtain ⟨_,hi,hr⟩ := h.mass_at t ht
    exact ⟨hi,(le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)).trans
      (hr.trans h2),ae_of_all _ fun z => (hb (t,z)).2.2.trans h3⟩

end EnergyPath

end
end JabinWang.JFA.Split
