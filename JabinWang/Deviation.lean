import JabinWang.DeviationMinimum

/-!
# Double cancellation, entropy coercivity and the infimum in Section 2.2
-/

namespace JabinWang
open MeasureTheory InformationTheory Finset Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {N : ℕ}
  {p g : X → ℝ} {K : X → X → ℝ} {B : ℝ}

/-- Apply the signed difference of expectations twice. This order of
integration also makes sense for comparison laws with atoms. -/
noncomputable def lawGap (ν μ : Measure X) (φ : X → ℝ) :=
  (∫ x, φ x ∂ν) - ∫ x, φ x ∂μ

theorem populationInteraction_cancel (hc : DoubleCentered μ K)
    (hi : Integrable (Function.uncurry K) (ν.prod ν))
    (hm : Integrable (Function.uncurry K) (μ.prod ν)) :
    populationInteraction ν K = lawGap ν μ (fun x => lawGap ν μ (K x)) := by
  have hz := integral_integral_swap hm
  simp only [hc.1,integral_zero] at hz
  rw [populationInteraction,integral_prod _ hi]
  simp only [lawGap,Function.uncurry,hc.2,sub_zero,hz]

variable (hK : Measurable (Function.uncurry K)) (hc : DoubleCentered μ K)
  (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |K x y| ≤ g x)
  (hlp : LpGrowth μ g B)

include hK hc hg hb hlp

theorem finiteKL_double_cancellation (hB : 0 ≤ B) (hD : klDiv ν μ ≠ ∞) :
    populationInteraction ν K = lawGap ν μ (fun x => lawGap ν μ (K x)) := by
  refine populationInteraction_cancel hc (populationInteraction_finite hK hg hb hlp hB hD) ?_
  have hi : Integrable g μ := by simpa only [pow_one] using hlp.integrable_pow hg 1
  have hf : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  exact (hi.comp_fst ν).mono' hK.aestronglyMeasurable
    ((hf.quasiMeasurePreserving.ae hb).mono fun z hz => hz z.2)

omit hK hc hg hb hlp in
theorem theorem4Gamma_coercive (hB : 0 ≤ B) (hs : theorem4Gamma B < 1) :
    8 * Real.exp 1 ^ 2 * B < 1 := by
  have he : Real.exp 1 ≤ 4 := by
    have h : Real.exp (1 / 2) ≤ 2 := (Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num)).trans_eq (by norm_num)
    have h' := pow_le_pow_left₀ (Real.exp_pos _).le h 2
    rw [sq,← Real.exp_add,show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at h'
    norm_num at h'
    exact h'
  have hb' : 1600 * B < 1 := by
    unfold theorem4Gamma at hs
    nlinarith [show 0 ≤ Real.exp 1 ^ 4 * B ^ 2 by positivity]
  have ht : 8 * Real.exp 1 ^ 2 ≤ 1600 := by
    nlinarith [pow_le_pow_left₀ (Real.exp_pos _).le he 2]
  exact (mul_le_mul_of_nonneg_right ht hB).trans_lt hb'

omit hg hb hlp in
/-- Theorem 4 forces the entropy minimizer to be the sampling law, even
for the measurable interactions allowed by its row growth hypothesis. -/
theorem theorem4_deviation (hrows : ∀ᵐ x ∂μ, BddAbove (Set.range fun z => |K x z|))
    (hm : AEStronglyMeasurable (rowSup K) μ) (hfin : lpRate μ (rowSup K) < ⊤)
    (hs : theorem4Gamma (lpRate μ (rowSup K)).toReal < 1) :
    deviationInfimum μ K = 0 ∧
    ∀ ν : Measure X, IsProbabilityMeasure ν → (deviationFunctional μ K ν = 0 ↔ ν = μ) := by
  have hpos (x : X) : 0 ≤ rowSup K x := Real.iSup_nonneg fun _ => abs_nonneg _
  have hen : ∀ᵐ x ∂μ, ∀ z, |K x z| ≤ rowSup K x :=
    hrows.mono fun _ hx z => le_ciSup hx z
  have hLp := lpGrowth_of_rate hm hfin
  have hr := theorem4Gamma_coercive ENNReal.toReal_nonneg hs
  exact ⟨deviationInfimum_eq_zero hK hc hpos hen hLp ENNReal.toReal_nonneg hr,
    fun _ _ => deviationFunctional_eq_zero_iff hK hc hpos hen hLp ENNReal.toReal_nonneg hr⟩

end JabinWang
