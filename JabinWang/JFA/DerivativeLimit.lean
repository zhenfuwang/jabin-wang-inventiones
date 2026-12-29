import JabinWang.JFA.CompactTestDensity

/-!
# Local weak convergence of the derivatives of Lipschitz profiles
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open Metric JabinWang.Existence
open scoped Topology ContDiff

variable {Y I : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν m : Measure Y} [ν.IsAddHaarMeasure]
    {S O : Set Y} {L A : ℝ} {p : Y → ℝ} {u : I → Y → ℝ} {l : Filter I} {W : Y → Y}

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem StrongLimit.compact_pair (h : StrongLimit m u l p)
    (hu : ∀ i, Continuous (u i)) (hp : Continuous p)
    {φ : Y → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun i => ∫ x, u i x * φ x ∂ν) l (𝓝 (∫ x, p x * φ x ∂ν)) := by
  have hi := hc.integrable_of_hasCompactSupport (μ := ν) hs
  have hh (f : Y → ℝ) (hf : Continuous f) : Integrable (fun x => f x * φ x) ν :=
    (hf.mul hc).integrable_of_hasCompactSupport hs.mul_left
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := ∫ x, |φ x| ∂ν
  have hm : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  let r := ε / (M+1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r * M < ε := by
    have he : r * (M+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.compact _ hs.isCompact) r hr] with i hi'
  rw [dist_comm,dist_eq_norm,← integral_sub (hh p hp) (hh _ (hu i))]
  refine lt_of_le_of_lt ?_ hr'
  unfold M
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.abs.const_mul r) (ae_of_all _ fun x => ?_)
  by_cases hx : φ x = 0
  · simp [hx]
  rw [← sub_mul,norm_mul,← dist_eq_norm,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hi' _ (subset_tsupport φ hx)).le (abs_nonneg _)

theorem derivative_measurable (p : Y → ℝ) (v : Y) :
    Measurable (fun x => fderiv ℝ p x v) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp
    ((measurable_fderiv ℝ p).prodMk measurable_const)

omit [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem Regular.derivative_bound (h : Regular m W L A p) (x : Y) :
    ‖fderiv ℝ p x‖ ≤ L :=
  norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.of_dist_le_mul (K := ⟨L,h.positive⟩) h.lip)

omit [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem Regular.direction_bound (h : Regular m W L A p) (x v : Y) :
    ‖fderiv ℝ p x v‖ ≤ L * ‖v‖ :=
  ((fderiv ℝ p x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (h.derivative_bound x) (norm_nonneg _))

theorem StrongLimit.local_derivative (h : StrongLimit m u l p)
    (hu : ∀ i, Regular m W L A (u i)) (hp : Regular m W L A p)
    (ho : m = ν.restrict O) (hm : MeasurableSet O) (hs : MeasurableSet S)
    (hb : Bornology.IsBounded S) (v : Y) :
    Weak (m.restrict S) l (fun i x => fderiv ℝ (u i) x v) (fun x => fderiv ℝ p x v) := by
  rw [ho,Measure.restrict_restrict hs]
  refine weak_on_bounded (hs.inter hm) (hb.subset inter_subset_left)
    (fun i => derivative_measurable _ _) (derivative_measurable _ _)
    (fun i x => (hu i).direction_bound x v) (fun x => hp.direction_bound x v) ?_
  intro ψ hd hc
  have he (f : Y → ℝ) (hf : Regular m W L A f) :
      (∫ x, fderiv ℝ f x v * ψ x ∂ν) = -∫ x, f x * fderiv ℝ ψ x v ∂ν :=
    by rw [weak_differential
      (LipschitzWith.of_dist_le_mul (K := ⟨L,hf.positive⟩) hf.lip) v ψ hd hc,neg_neg]
  simp_rw [fun i => he _ (hu i),he p hp]
  exact (h.compact_pair (fun i => (hu i).continuous) hp.continuous
    ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)).neg


end
end JabinWang.JFA.Split
