import JabinWang.PeriodicEntropyTests
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Separation of particle densities by smooth joint tests

The exceptional time set may initially depend on the test. Approximate
indicators of a countable generating family and intersect the resulting
full-measure sets of times. Uniqueness of probability measures on a
generating π-system then identifies the two densities on each good slice.
-/

namespace JabinWang
open MeasureTheory MeasurableSpace Set Filter
open scoped Topology ENNReal

/-- Finite intersections of a sequence of generators still form a
countable family. -/
private theorem countable_generating_pi (Ω : Type*) [m : MeasurableSpace Ω]
    [CountablyGenerated Ω] :
    ∃ D : Set (Set Ω), D.Countable ∧ m = generateFrom D ∧ IsPiSystem D := by
  let F (I : Finset ℕ) := ⋂ i ∈ (I : Set ℕ), natGeneratingSequence Ω i
  refine ⟨range F, countable_range _, ?_, ?_⟩
  · refine le_antisymm ((generateFrom_natGeneratingSequence Ω).symm.le.trans
      (generateFrom_mono ?_)) (generateFrom_le ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨{i}, by simp only [F, Finset.coe_singleton, biInter_singleton]⟩
    · rintro _ ⟨I, rfl⟩
      exact MeasurableSet.biInter I.countable_toSet fun i _ => measurableSet_natGeneratingSequence i
  · rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact ⟨I ∪ J, by simp only [F, Finset.coe_union, biInter_union]⟩

private theorem density_eq_of_pi {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Set (Set Ω)} (hgen : m = generateFrom D) (hpi : IsPiSystem D)
    {p q : Ω → ℝ} (hp : Measurable p ∧ (∀ x, 0 ≤ p x) ∧ (∫ x, p x ∂μ) = 1)
    (hq : Measurable q ∧ (∀ x, 0 ≤ q x) ∧ (∫ x, q x ∂μ) = 1)
    (heq : ∀ S ∈ D, (∫ x in S, p x ∂μ) = ∫ x in S, q x ∂μ) : p =ᵐ[μ] q := by
  haveI := isProbabilityMeasure_withDensity_of_mass hp.2.1 hp.2.2
  haveI := isProbabilityMeasure_withDensity_of_mass hq.2.1 hq.2.2
  have h : (μ.withDensity fun x => ENNReal.ofReal (p x)) =
      (μ.withDensity fun x => ENNReal.ofReal (q x)) := by
    refine ext_of_generate_finite D hgen hpi ?_ (by simp)
    intro S hS
    have hm : MeasurableSet S := hgen.ge S (measurableSet_generateFrom hS)
    rw [withDensity_apply _ hm, withDensity_apply _ hm,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hp.2.2).restrict
        (ae_of_all _ hp.2.1),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hq.2.2).restrict
        (ae_of_all _ hq.2.1), heq S hS]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hp.1.ennreal_ofReal.aemeasurable
    hq.1.ennreal_ofReal.aemeasurable).mp h] with x hx
  simpa only [ENNReal.toReal_ofReal (hp.2.1 x), ENNReal.toReal_ofReal (hq.2.1 x)]
    using congrArg ENNReal.toReal hx

variable {N d : ℕ}

/-- A test-dependent null set of times can be replaced by one null set
outside which the full joint laws agree. -/
theorem ae_eq_of_joint_tests {p q : ℝ → (Fin N → Cell d) → ℝ} {t : ℝ}
    (hp : ∀ s ∈ Icc 0 t, Measurable (p s) ∧ (∀ x, 0 ≤ p s x) ∧
      (∫ x, p s x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (hq : ∀ s ∈ Icc 0 t, Measurable (q s) ∧ (∀ x, 0 ≤ q s x) ∧
      (∫ x, q s x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h : ∀ φ, JointPeriodicTest φ → ∀ᵐ s ∂volume.restrict (Icc 0 t),
      (∫ x, p s x * φ x ∂Measure.pi (fun _ => torusVolume d)) =
        ∫ x, q s x * φ x ∂Measure.pi (fun _ => torusVolume d)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), p s =ᵐ[Measure.pi (fun _ => torusVolume d)] q s := by
  let μ := Measure.pi (fun _ : Fin N => torusVolume d)
  obtain ⟨D, hD, hgen, hpi⟩ := countable_generating_pi (Fin N → Cell d)
  have heq : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ S ∈ D,
      (∫ x in S, p s x ∂μ) = ∫ x in S, q s x ∂μ := by
    rw [ae_ball_iff hD]
    intro S hS
    have hSm : MeasurableSet S := hgen.ge S (measurableSet_generateFrom hS)
    let φ := S.indicator (fun _ => (1 : ℝ))
    have hφ : Measurable φ := measurable_const.indicator hSm
    have hb (x) : |φ x| ≤ 1 := by by_cases hx : x ∈ S <;> simp [φ, hx]
    obtain ⟨ψ, hψ, ⟨C, hC⟩, hlim⟩ := exists_jointPeriodicTest_seq hφ ⟨1, hb⟩
    have ht (f : (Fin N → Cell d) → ℝ) (hf : Integrable f μ) :
        Tendsto (fun n => ∫ x, f x * ψ n x ∂μ) atTop (𝓝 (∫ x in S, f x ∂μ)) := by
      have he : S.indicator f = fun x => f x * φ x := by
        funext x
        by_cases hx : x ∈ S <;> simp [φ, hx]
      rw [← integral_indicator hSm, he]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * C)
        (fun n => hf.aestronglyMeasurable.mul (hψ n).1.continuous.aestronglyMeasurable)
        (hf.norm.mul_const C) ?_ (hlim.mono fun x hx => hx.const_mul (f x))
      exact fun n => ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs (ψ n x)]
        exact mul_le_mul_of_nonneg_left (hC n x) (norm_nonneg _)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_all_iff.mpr (fun n => h _ (hψ n))] with s hs htest
    exact tendsto_nhds_unique_of_eventuallyEq
      (ht _ (integrable_of_integral_eq_one (hp s hs).2.2))
      (ht _ (integrable_of_integral_eq_one (hq s hs).2.2))
      (Eventually.of_forall htest)
  filter_upwards [ae_restrict_mem measurableSet_Icc, heq] with s hs hs'
  exact density_eq_of_pi hgen hpi (hp s hs) (hq s hs) hs'

/-- The fixed-time version applies in particular to the initial trace. -/
theorem eq_of_joint_tests {p q : (Fin N → Cell d) → ℝ}
    (hp : Measurable p ∧ (∀ x, 0 ≤ p x) ∧ (∫ x, p x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (hq : Measurable q ∧ (∀ x, 0 ≤ q x) ∧ (∫ x, q x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (h : ∀ φ, JointPeriodicTest φ → (∫ x, p x * φ x ∂Measure.pi (fun _ => torusVolume d)) =
      ∫ x, q x * φ x ∂Measure.pi (fun _ => torusVolume d)) :
    p =ᵐ[Measure.pi (fun _ => torusVolume d)] q := by
  have heq := ae_eq_of_joint_tests (t := 1) (p := fun _ => p) (q := fun _ => q)
    (fun _ _ => hp) (fun _ _ => hq) (fun φ hφ => ae_of_all _ fun _ => h φ hφ)
  haveI : (ae (volume.restrict (Icc (0 : ℝ) 1))).NeBot :=
    ae_neBot.mpr (by simp [Measure.restrict_eq_zero, Real.volume_Icc])
  exact heq.exists.choose_spec

end JabinWang
