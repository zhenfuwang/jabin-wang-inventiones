import JabinWang.JFA.MovingTail
import JabinWang.JFA.WeightedEntropy
import JabinWang.AlmostEverywhereTime

/-!
# Tail control and a dissipation bound on infinite phase volume

Use the Boltzmann inequality only at almost every time. The cumulative
Fisher information has a continuous representative given by its time
integral, so the final bound holds at the endpoint T as well.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
noncomputable section

variable {ι V Y : Type*} [Fintype ι]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V] {X : Coordinates ι Y V}
  {m : Measure Y} [SigmaFinite m] {p : ℝ → Y → ℝ}
  {μ : Measure (Phase V)} {D : Boundary Y}
  {W : Phase V → ℝ} {M L β τ T : ℝ} {b U : ℝ → Y → ι → V}

/-- The moving weight descends to the position quotient and has the
same exponential integral at every time. -/
structure WeightMotion (X : Coordinates ι Y V) (D : Boundary Y) (μ : Measure (Phase V))
    (W : Phase V → ℝ) (β : ℝ) : Prop where
  glued : D.Glued (traveling X W)
  travel : ∀ s : ℝ, TailWeight μ (fun z => W (foot (s,z))) β

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem SmoothWeight.freeMotion {dx dv : Measure V} [dx.IsAddHaarMeasure] [dv.IsAddHaarMeasure]
    (h : SmoothWeight (dx.prod dv) W L β) (X : Coordinates ι Y V) :
    WeightMotion X (.free Y) (dx.prod dv) W β :=
  ⟨Boundary.free_glued _,h.toTailWeight.travel⟩

namespace KineticLaw
variable (h : KineticLaw X m p b U τ T D) (hp : Dissipates m p U τ T)
  (hW : SmoothWeight μ W L β) (hF : WeightMotion X D μ W β)
  (hM : 0 ≤ M) (hb : ∀ s ∈ Icc 0 T, ∀ y i, ‖b s y i‖ ≤ M)
  (hi : Integrable (siteSum X.site W) (laws m p 0))

include h hp hW hF hM hb hi

theorem tail : TailControl m μ X.site p T := by
  let C := (∫ y, siteSum X.site W y ∂laws m p 0) +
    T * (Fintype.card ι * travelCost L M τ T) + accumulated (laws m p) (fisher τ U) T / 2
  refine ⟨|C|,abs_nonneg _,β,hW.mass_nonneg,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hu := h.moving_bound hp hW hF.glued hb hi hs
  have he := hp.fisher.monotone_time hs (ae_of_all _ fun t =>
    ae_of_all _ fun z => dissipation_nonneg hp.nonneg (U t) z)
  refine ⟨_,hF.travel s,hu.1,hu.2.trans ((add_le_add (add_le_add le_rfl ?_)
    (div_le_div_of_nonneg_right he (by norm_num))).trans (le_abs_self C))⟩
  exact mul_le_mul_of_nonneg_right hs.2 (mul_nonneg (Nat.cast_nonneg _)
    (cost_nonneg hW.constant hM hp.nonneg (hs.1.trans hs.2)))

/-- The right side uses initial entropy relative to the moving weight.
It does not rely on positivity of the absolute Boltzmann entropy. -/
theorem dissipation_bound (hT : 0 < T) (hx : Sites m μ X.site) :
    accumulated (laws m p) (fisher τ U) T ≤
      2 * (logMean m (p 0) (p 0) + (∫ y, siteSum X.site W y ∂laws m p 0) +
        Fintype.card ι * (β + T * travelCost L M τ T)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hp.fisher.time left_mem_uIcc
  rw [uIcc_of_le hT.le] at hc
  refine le_of_ae_le_Icc hT hc.lowerSemicontinuousOn continuousOn_const ?_ T (right_mem_Icc.mpr hT.le)
  filter_upwards [ae_restrict_mem measurableSet_Icc,hp.traces] with s hs hd
  obtain ⟨hj,hu⟩ := h.moving_bound hp hW hF.glued hb hi hs
  have hv : -pairing m p (traveling X W) s ≤ logMean m (p s) (p s) + Fintype.card ι * β :=
    (hF.travel s).entropy hx hd.density hd.integrable hj
  have ht := mul_le_mul_of_nonneg_right hs.2
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      (cost_nonneg hW.constant hM hp.nonneg hT.le))
  have he := hd.entropy
  unfold accumulated at hu he
  linarith only [ht,he,hv,hu]

end KineticLaw
end
end JabinWang.JFA
