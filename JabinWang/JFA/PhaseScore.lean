import JabinWang.JFA.ReferenceEstimates

/-!
# The Euclidean length in the hypothesis of Proposition 2

The product norm on phase space has a sum as its dual norm. Here we
pass from the ordinary Euclidean length to that sum with the sharp
factor √2, and back to Euclidean length without loss.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
    {ν : Measure (Phase V)} {X G : Phase V → V}
    {Y : Point V → V} {S : ℝ → Phase V → V}

/-- Euclidean norm of the logarithmic phase gradient, zero on vacuum. -/
def phaseScore (p : Phase V → ℝ) (X G : Phase V → V) (z : Phase V) :=
  Real.sqrt (‖X z‖^2 + ‖G z‖^2) / p z

omit [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem phaseScore_comparison (X G : Phase V → V) (z : Phase V) (hz : 0 ≤ p z) :
    phaseScore p X G z ≤ scoreSize p X G z ∧
      scoreSize p X G z ≤ Real.sqrt 2 * phaseScore p X G z := by
  unfold phaseScore scoreSize
  constructor
  · apply div_le_div_of_nonneg_right _ hz
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by
      nlinarith [mul_nonneg (norm_nonneg (X z)) (norm_nonneg (G z))]⟩
  · rw [← mul_div_assoc,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply div_le_div_of_nonneg_right _ hz
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖X z‖ - ‖G z‖)])

omit [FiniteDimensional ℝ V] in
theorem SobolevDatum.of_phaseScore (hm : μ ≪ ν) (hp : Density μ p)
    (hb : MemLp p ∞ ν) (hx : MemLp X ∞ ν) (hg : MemLp G ∞ ν)
    (hX : ∀ v, WeakPartial ν p (fun z => ⟪X z,v⟫) (v,0))
    (hG : ∀ v, WeakPartial ν p (fun z => ⟪G z,v⟫) (0,v))
    (hd : 0 < δ) (hi : Integrable (fun z => p z * Real.exp (δ * phaseScore p X G z)) μ) :
    SobolevDatum μ ν p X G (δ / Real.sqrt 2) ∧
      initialIntegral μ p X G (δ / Real.sqrt 2) ≤
        ∫ z, p z * Real.exp (δ * phaseScore p X G z) ∂μ := by
  have hm' : AEMeasurable (scoreSize p X G) μ :=
    ((hx.aemeasurable.norm.add hg.aemeasurable.norm).div hb.aemeasurable).mono_ac hm
  have hle (z) : p z * Real.exp (δ / Real.sqrt 2 * scoreSize p X G z) ≤
      p z * Real.exp (δ * phaseScore p X G z) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hp.nonneg z)
    refine (mul_le_mul_of_nonneg_left (phaseScore_comparison X G z (hp.nonneg z)).2
      (by positivity : 0 ≤ δ / Real.sqrt 2)).trans_eq ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hj : Integrable (fun z => p z * Real.exp (δ / Real.sqrt 2 * scoreSize p X G z)) μ := by
    refine hi.mono' (hp.measurable.aemeasurable.mul
      (aemeasurable_const.mul hm').exp).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg z) (Real.exp_pos _).le)]
    exact hle z
  exact ⟨⟨hp,hb,hx,hg,hX,hG,by positivity,hj⟩,integral_mono hj hi hle⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem phaseScore_exponential (hp : Density μ p) (hx : Measurable X) (hg : Measurable G)
    (he : ExponentialBound (lawOfDensity μ p) (scoreSize p X G) δ θ) :
    ExponentialBound (lawOfDensity μ p) (phaseScore p X G) δ θ := by
  have hm : Measurable (phaseScore p X G) :=
    ((hx.norm.pow_const 2).add (hg.norm.pow_const 2)).sqrt.div hp.measurable
  have hle z := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (phaseScore_comparison X G z (hp.nonneg z)).1 he.positive.le)
  have hi : Integrable (fun z => Real.exp (δ * phaseScore p X G z)) (lawOfDensity μ p) := by
    refine he.integrable.mono' (measurable_const.mul hm).exp.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle z
  exact ⟨he.positive,hm,fun z => div_nonneg (Real.sqrt_nonneg _) (hp.nonneg z),hi,
    (integral_mono hi he.integrable hle).trans he.bound⟩


omit [FiniteDimensional ℝ V] in
theorem ReferenceEstimates.phase_exponential
    (h : ReferenceEstimates μ ν p X G q Y S τ T δ θ) (hq : DensityPath μ q T)
    (hy : Measurable Y) (hs : Measurable (Function.uncurry S)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ExponentialBound (laws μ q t) (phaseScore (q t) (fun z => Y (t,z))
      (fun z => velocityGradient q S (t,z))) δ θ := by
  have hg : Measurable (velocityGradient q S) := hq.measurable.smul hs
  exact phaseScore_exponential (hq.density t ht)
    (hy.comp (measurable_const.prodMk measurable_id))
    (hg.comp (measurable_const.prodMk measurable_id)) (h.exponential t ht)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem ReferenceEstimates.phase_polynomial
    (h : ReferenceEstimates μ ν p X G q Y S τ T δ θ) (hp : Density μ p)
    (hq : DensityPath μ q T) (hτ : τ = 0) (hk : 0 < k) {C : ℝ} (hc : 0 ≤ C)
    (h0 : ∀ᵐ z ∂μ, phaseScore p X G z ≤ C * (1 + ‖z.1‖^k + ‖z.2‖^k)) :
    ∃ F ≥ 0, PolynomialScore μ S k (F * Real.exp (F*T)) T ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ z ∂μ,
        phaseScore (q t) (fun y => Y (t,y)) (fun y => velocityGradient q S (t,y)) z ≤
          F * Real.exp (F*T) * (1 + ‖z.1‖^k + ‖z.2‖^k) := by
  have hi : ∀ᵐ z ∂μ, scoreSize p X G z ≤ Real.sqrt 2 * C * (1 + ‖z.1‖^k + ‖z.2‖^k) := by
    filter_upwards [h0] with z hz
    rw [mul_assoc]
    exact (phaseScore_comparison X G z (hp.nonneg z)).2.trans
      (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _))
  obtain ⟨F,hF,hs,hu⟩ := h.polynomial hτ k hk _ (by positivity) hi
  refine ⟨F,hF,hs,fun t ht => ?_⟩
  filter_upwards [hu t ht] with z hz
  exact (phaseScore_comparison _ _ z ((hq.density t ht).nonneg z)).1.trans hz

end
end JabinWang.JFA
