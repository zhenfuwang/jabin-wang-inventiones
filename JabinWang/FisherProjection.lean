import JabinWang.MarginalIntegration

/-!
# Projection of relative Fisher information

The reference score can be any measurable field on the observed
variables. The density and its derivative are averaged in unweighted
configuration volume. The projected Fisher integrand is bounded by
the average of the original integrand.
-/

namespace JabinWang
open MeasureTheory Set

variable {N k : ℕ} {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {μ : Measure X} [IsProbabilityMeasure μ] {t : ℝ}
  {f : ℝ × (Fin N → X) → ℝ} {u : ℝ × (Fin N → X) → E}

namespace DensityGradientData

omit [InnerProductSpace ℝ E] in
theorem fibers (h : DensityGradientData (configurationMeasure μ N t) f u) (a : Fin k ↪ Fin N) :
    ∀ᵐ z ∂configurationMeasure μ k t,
      DensityGradientData (Measure.pi fun _ => μ)
        (fun y => f (joinLabels a (z, y))) (fun y => u (joinLabels a (z, y))) := by
  filter_upwards [ae_joinLabels a h.nonneg, (integrable_joinLabels a h.density).prod_right_ae,
    (integrable_joinLabels a h.gradient).prod_right_ae, ae_joinLabels a h.vacuum]
    with z hp hi hu hv using ⟨hp, hi, hu, hv⟩

theorem project (h : DensityGradientData (configurationMeasure μ N t) f u) (a : Fin k ↪ Fin N) :
    DensityGradientData (configurationMeasure μ k t) (averageLabels μ a f) (averageLabels μ a u) :=
  ⟨(h.fibers a).mono fun _ hz => integral_nonneg_of_ae hz.nonneg,
    integrable_averageLabels a h.density, integrable_averageLabels a h.gradient,
    (h.fibers a).mono fun _ hz => hz.vacuum_average⟩

variable [CompleteSpace E] {a : Fin k ↪ Fin N} {b : ℝ × (Fin k → X) → E}

theorem cost_fibers (h : DensityGradientData (configurationMeasure μ N t) f u)
    (hi : Integrable (fun z => fisherCost (f z) (u z) (b (projectLabels a z)))
      (configurationMeasure μ N t)) :
    ∀ᵐ z ∂configurationMeasure μ k t,
      fisherCost (averageLabels μ a f z) (averageLabels μ a u z) (b z) ≤
        averageLabels μ a (fun y => fisherCost (f y) (u y) (b (projectLabels a y))) z := by
  filter_upwards [h.fibers a, (integrable_joinLabels a hi).prod_right_ae] with z hz hu
  simp only [averageLabels, project_joinLabels] at hu ⊢
  exact hz.fisherCost_le hu

omit [CompleteSpace E] in
theorem cost_measurable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {p : Y → ℝ} {v w : Y → E} (h : DensityGradientData ν p v) (hw : AEStronglyMeasurable w ν) :
    AEStronglyMeasurable (fun z => fisherCost (p z) (v z) (w z)) ν := by
  have he := ((h.density.aemeasurable.inv.aestronglyMeasurable.smul
    h.gradient.aestronglyMeasurable).sub hw).norm
  simp only [fisherCost, sq]
  exact h.density.aestronglyMeasurable.mul (he.mul he)

/-- Projection controls integrability as well as the value of the energy. -/
theorem cost_projection (h : DensityGradientData (configurationMeasure μ N t) f u)
    (hb : AEStronglyMeasurable b (configurationMeasure μ k t))
    (hi : Integrable (fun z => fisherCost (f z) (u z) (b (projectLabels a z)))
      (configurationMeasure μ N t)) :
    let J := fun z => fisherCost (averageLabels μ a f z) (averageLabels μ a u z) (b z)
    Integrable J (configurationMeasure μ k t) ∧
    (∫ z, J z ∂configurationMeasure μ k t) ≤
      ∫ y, fisherCost (f y) (u y) (b (projectLabels a y)) ∂configurationMeasure μ N t := by
  intro J
  have hf := h.cost_fibers hi
  have ha := integrable_averageLabels a hi
  have hm := h.project a
  have hj : Integrable J (configurationMeasure μ k t) := by
    refine ha.mono' (hm.cost_measurable hb) ?_
    filter_upwards [hf, hm.nonneg] with z hz hp
    rw [Real.norm_of_nonneg (fisherCost_nonneg hp _ _)]
    exact hz
  exact ⟨hj, (integral_mono_ae hj ha hf).trans_eq (integral_averageLabels a hi)⟩

end DensityGradientData
end JabinWang
