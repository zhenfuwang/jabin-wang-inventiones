import JabinWang.JFA.WeakData

/-!
# The exponential score bound controls the dissipation of the reference

This gives weak continuity of the reference law directly from its
second-order equation, including both endpoints.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section

variable {δ θ T B : ℝ}

theorem square_exp (hd : 0 < δ) {x : ℝ} (hx : 0 ≤ x) :
    x^2 ≤ (2/δ)^2 * Real.exp (δ*x) := by
  have h : x ≤ (2/δ) * Real.exp (δ*x/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith [Real.add_one_le_exp (δ*x/2)]
  rw [show δ*x = (δ*x/2) + (δ*x/2) by ring, Real.exp_add,← sq,← mul_pow]
  exact pow_le_pow_left₀ hx h 2

theorem DensityPath.path_of_bound {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
    [SigmaFinite m] {p f : ℝ → Y → ℝ}
    (hp : DensityPath m p T) (hT : 0 ≤ T)
    (hm : Measurable (Function.uncurry f)) (hn : ∀ t y, 0 ≤ f t y)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 T), Integrable (f t) (laws m p t) ∧
      (∫ y, f t y ∂laws m p t) ≤ B) :
    PathIntegrable (laws m p) f T := by
  refine ⟨hb.mono fun _ h => h.1,?_⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  have hc := ((hp.measurable.mul hm).stronglyMeasurable.integral_prod_right'
    (ν := m)).aestronglyMeasurable (μ := volume.restrict (Icc 0 T))
  refine Integrable.of_bound (hc.congr ?_) B ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ((hp.density t ht).integral _).symm
  · filter_upwards [hb] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (hn t))]
    exact ht.2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {μ : Measure (Phase V)} [SigmaFinite μ]
  {K : V → V → V} {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}
  {q : ℝ → Phase V → ℝ} {S : ℝ → Phase V → V} {σ M : ℝ}

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem ScoreBound.fisher_path (hs : ScoreBound μ q S δ θ T)
    (hp : DensityPath μ q T) (hm : Measurable (Function.uncurry S))
    (hT : 0 ≤ T) (hσ : 0 ≤ σ) :
    PathIntegrable (laws μ q) (fisher σ (singleScore S)) T := by
  have he : fisher σ (singleScore S) = fun s z => σ * ‖S s z‖^2 := by
    funext s z
    simp [fisher,singleScore,dissipation]
  rw [he]
  refine hp.path_of_bound (B := (σ * (2/δ)^2) * θ) hT
    (measurable_const.mul (hm.norm.pow_const 2)) (fun _ _ => by positivity) ?_
  filter_upwards [hs.2.2] with s h
  have hj := h.integrable.const_mul (σ * (2/δ)^2)
  have hu (z) : σ * ‖S s z‖^2 ≤ (σ * (2/δ)^2) * Real.exp (δ * ‖S s z‖) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (square_exp hs.1 (norm_nonneg _)) hσ
  have hi : Integrable (fun z => σ * ‖S s z‖^2) (laws μ q s) := by
    refine hj.mono' (measurable_const.mul (h.measurable.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hu z
  refine ⟨hi,(integral_mono hi hj hu).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.bound (by positivity)

/-- The raw equation and the weak gradient suffice to invoke the flux rules
also for the reference, without assuming its entropy inequality. -/
theorem ScoreBound.weak (hs : ScoreBound μ q S δ θ T)
    (hp : DensityPath μ q T) (hm : Measurable (Function.uncurry S))
    (hv : ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ v,
      WeakPartial μ (q s) (fun z => q s z * ⟪S s z,v⟫) (0,v))
    (he : KineticPDE (single V) μ e q (singleScore (meanDrift μ Prod.fst K q)) σ T)
    (hK : BoundedForce K M) (hT : 0 ≤ T) (hσ : 0 ≤ σ) :
    WeakVlasov μ K q S σ T := by
  have hu : FluxScore (single V) μ q (singleScore S) σ T :=
    ⟨fun _ => hm,fun _ => hv.mono fun _ h _ v => h v⟩
  exact he.vlasov hp hu hK hT hσ (hs.fisher_path hp hm hT hσ)

end
end JabinWang.JFA
