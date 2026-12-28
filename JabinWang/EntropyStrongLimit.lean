import JabinWang.EntropyGap

/-!
# Strong convergence at an entropy continuity point

Convergence of all bounded measurable pairings and convergence of
entropy give convergence in L¹. This statement works for arbitrary
filters, and hence also for the essential time filter in Definition 2.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped Topology ENNReal

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {p : X → ℝ} {q : ι → X → ℝ} {l : Filter ι}

theorem FiniteEntropyDensity.exists_small_gap (hp : FiniteEntropyDensity μ p)
    (hm : Measurable p) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ, BoundedObservable φ ∧ entropyGap μ p φ < ε := by
  by_contra! h
  have ht : ∀ φ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      entropyTest μ p (fun _ => 1) φ ≤ logPairing μ p p - ε := by
    intro φ hφ hb
    exact le_sub_comm.mpr (h φ ⟨hφ, hb⟩)
  have hu := (entropy_of_test_bound hp.nonneg (ae_of_all _ fun _ => zero_lt_one)
    hp.mass (by simp) hm measurable_const ht).2
  simp only [div_one, logPairing] at hu
  linarith

/-- It is enough to know convergence on a family of tests approaching
the entropy dual optimum at the target density. -/
theorem tendsto_l1_integral_of_small_gaps (hp : FiniteEntropyDensity μ p) (hm : Measurable p)
    (hq : ∀ᶠ i in l, FiniteEntropyDensity μ (q i) ∧ Measurable (q i))
    (hw : ∀ ε > (0:ℝ), ∃ φ, BoundedObservable φ ∧ entropyGap μ p φ < ε ∧
      Tendsto (fun i => ∫ x, q i x * φ x ∂μ) l (𝓝 (∫ x, p x * φ x ∂μ)))
    (he : Tendsto (fun i => logPairing μ (q i) (q i)) l (𝓝 (logPairing μ p p))) :
    Tendsto (fun i => ∫ x, ‖(q i - p) x‖ ∂μ) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le (integral_nonneg fun _ => norm_nonneg _), fun ε hε => ?_⟩
  obtain ⟨φ, hφ, hgap, htest⟩ := hw _ (show 0 < ε ^ 2 / 8 by positivity)
  have ht : Tendsto (fun i => entropyGap μ (q i) φ) l (𝓝 (entropyGap μ p φ)) :=
    he.sub ((htest.add_const 1).sub_const _)
  filter_upwards [ht.eventually (gt_mem_nhds hgap), hq] with i hi hi'
  have hsq := l1_sq_le_entropyGap hi'.1 hp hi'.2 hm hφ
  change entropyGap μ (q i) φ < ε ^ 2 / 8 at hi
  exact lt_of_not_ge fun h => by
    linarith only [hsq, hgap, hi, pow_le_pow_left₀ hε.le h 2]

theorem tendsto_l1_integral_of_entropy (hp : FiniteEntropyDensity μ p) (hm : Measurable p)
    (hq : ∀ᶠ i in l, FiniteEntropyDensity μ (q i) ∧ Measurable (q i))
    (hw : ∀ φ, BoundedObservable φ → Tendsto (fun i => ∫ x, q i x * φ x ∂μ)
      l (𝓝 (∫ x, p x * φ x ∂μ)))
    (he : Tendsto (fun i => logPairing μ (q i) (q i)) l (𝓝 (logPairing μ p p))) :
    Tendsto (fun i => ∫ x, ‖(q i - p) x‖ ∂μ) l (𝓝 0) := by
  refine tendsto_l1_integral_of_small_gaps hp hm hq (fun ε hε => ?_) he
  obtain ⟨φ,hφ,hgap⟩ := hp.exists_small_gap hm hε
  exact ⟨_,hφ,hgap,hw φ hφ⟩

theorem tendsto_l1_of_entropy (hp : FiniteEntropyDensity μ p) (hm : Measurable p)
    (hq : ∀ᶠ i in l, FiniteEntropyDensity μ (q i) ∧ Measurable (q i))
    (hw : ∀ φ, BoundedObservable φ → Tendsto (fun i => ∫ x, q i x * φ x ∂μ)
      l (𝓝 (∫ x, p x * φ x ∂μ)))
    (he : Tendsto (fun i => logPairing μ (q i) (q i)) l (𝓝 (logPairing μ p p))) :
    Tendsto (fun i => eLpNorm (q i - p) 1 μ) l (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal (tendsto_l1_integral_of_entropy hp hm hq hw he)
  rw [ENNReal.ofReal_zero] at ht
  refine ht.congr' (hq.mono fun i hi => ?_)
  dsimp only
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
    (hi.1.integrable.sub hp.integrable)]

end JabinWang
