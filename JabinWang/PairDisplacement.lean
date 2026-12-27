import JabinWang.PairSliceTest
import JabinWang.ScoreTestBound
import JabinWang.ClosedProduction
import JabinWang.DisplacementBound

/-!
# Weighted displacement densities for two-particle tests

The derivative of the displacement density is controlled by the score
of the first selected particle. Keeping that index explicit separates
the analytic estimate from the later averaging over labels.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E}

private theorem pair_majorant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {b M : Ω → ℝ} {D : Fin d → Ω → ℝ} {u : Ω → E}
    (he : Orthonormal ℝ e) (hu : MemLp u 2 μ)
    (hm : Measurable b) (hd : ∀ j, Measurable (D j))
    (hi : Integrable (fun z => M z ^ 2) μ) (h1 : (∫ z, M z ^ 2 ∂μ) ≤ 1)
    (hb : ∀ᵐ z ∂μ, |b z| ≤ M z ∧ ∑ j, D j z ^ 2 ≤ M z ^ 2) :
    let H := fun j z => ⟪u z, e j⟫ * b z + D j z
    let L := fun z => M z ^ 2 + 1 + ‖u z‖ ^ 2
    Integrable b μ ∧ (∀ j, Integrable (H j) μ) ∧ Integrable L μ ∧
      (∀ᵐ z ∂μ, 0 ≤ L z ∧ ∑ j, H j z ^ 2 ≤ L z ^ 2) ∧
      (∫ z, L z ∂μ) ≤ 1 + μ.real univ + ∫ z, ‖u z‖ ^ 2 ∂μ := by
  intro H L
  have hs := hu.integrable_norm_pow (p := 2) (by decide)
  have hL : Integrable L μ := (hi.add (integrable_const (1 : ℝ))).add hs
  have hq : ∀ᵐ z ∂μ, |b z| ≤ L z ∧ ∑ j, H j z ^ 2 ≤ L z ^ 2 :=
    hb.mono fun z hz => score_test_bound (D := fun j => D j z) he (u z) hz.1 hz.2
  have hq' : ∀ᵐ z ∂μ, 0 ≤ L z ∧ ∑ j, H j z ^ 2 ≤ L z ^ 2 :=
    hq.mono fun _ hz => ⟨(abs_nonneg _).trans hz.1, hz.2⟩
  refine ⟨hL.mono' hm.aestronglyMeasurable (hq.mono fun _ hz => hz.1), ?_, hL, hq', ?_⟩
  · intro j
    have hv := (hu.integrable (by norm_num)).inner_const (𝕜 := ℝ) (e j)
    exact integrable_of_sum_sq hL hq' j
      ((hv.aestronglyMeasurable.mul hm.aestronglyMeasurable).add (hd j).aestronglyMeasurable)
  · have h2 : Integrable (fun z => M z ^ 2 + 1) μ := hi.add (integrable_const _)
    unfold L
    rw [integral_add h2 hs, integral_add hi (integrable_const _), integral_const,
      smul_eq_mul, mul_one]
    exact add_le_add (add_le_add h1 le_rfl) le_rfl

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {s t : ℝ}
  {φ : ℝ → (Fin 2 → Cell d) → ℝ} {D : Fin d → ℝ → (Fin 2 → Cell d) → ℝ}
  {M : ℝ → ℝ}

/-- The signed displacement law weighted by the test has a periodic
W¹,¹ density. Its action can be estimated before taking a marginal. -/
theorem ParticleTestingData.pair_displacement (h : ParticleTestingData ρ w e F t)
    (he : Orthonormal ℝ e) (hs : s ∈ Icc 0 t) (hf : FisherData ρ w s)
    (hφ : PairSobolev φ D M t) (a : Fin 2 ↪ Fin N) :
    let μ := particleLaw (Measure.pi fun _ => torusVolume d) ρ s
    ∃ H p G L, DisplacementTest μ (fun z => z.2 (a 0) - z.2 (a 1)) (pairPull a φ) H p G ∧
      Integrable L μ ∧ (∀ᵐ z ∂μ, 0 ≤ L z ∧ ∑ j, H j z ^ 2 ≤ L z ^ 2) ∧
      (∫ z, L z ∂μ) ≤ 1 + s + ∫ z, ‖densityScore ρ w (a 0) z‖ ^ 2 ∂μ := by
  intro μ
  have hn (q) (hq : q ∈ Icc 0 s) := h.mass q (Icc_subset_Icc_right hs.2 hq)
  haveI : IsFiniteMeasure μ := particleLaw_finite h.measurable h.nonneg hn
  have hm : μ.real univ = s := by
    rw [measureReal_def, particleLaw_mass h.measurable h.nonneg hn, ENNReal.toReal_ofReal hs.1]
  obtain ⟨hi, h1⟩ := hφ.time_bound h.measurable h.nonneg h.mass hs
  have hu := (h.coordinates he hs hf).1 (a 0)
  let H := fun (j : Fin d) (z : ℝ × (Fin N → Cell d)) => ⟪densityScore ρ w (a 0) z, e j⟫ * pairPull a φ z + pairPull a (D j) z
  let L := fun z : ℝ × (Fin N → Cell d) => M z.1 ^ 2 + 1 + ‖densityScore ρ w (a 0) z‖ ^ 2
  obtain ⟨hb, hH, hL, hq, hc⟩ := pair_majorant (μ := μ) (M := fun z => M z.1)
    (D := fun j => pairPull a (D j)) (b := pairPull a φ) he hu
    (measurable_pairPull a hφ.measurable) (fun j => measurable_pairPull a (hφ.gradient j))
    hi h1 (hφ.bounds ρ hs.2 a)
  have hfg := fisherGradient_of_joint h.measurable h.nonneg h.mass he h.fisher h.gradient
  have hr (j) : RelativeCoordinate μ (a 0) (a 1) j (pairPull a φ) (H j) := by
    apply relativeCoordinate_time h.measurable h.nonneg hs hb (hH j)
    filter_upwards [jointScore_particleSlice h.measurable h.nonneg hfg h.gradient,
      densityScore_particleSlice h.measurable h.nonneg hfg,
      ae_restrict_mem measurableSet_Icc, hφ.slice] with q hj hu' hqt hφ'
    haveI := particleSlice_finite (h.nonneg q) (h.mass q hqt)
    exact PairSlice.relative (φ := φ) (D := D) hφ' a j hj (hu' (a 0))
  have hil := a.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨p, G, hp⟩ := exists_displacementTest (X := fun z => z.2 (a 0) - z.2 (a 1))
    (μ := μ) (by fun_prop) (relative_ae_particleLaw ρ s _ _ hil) hb hH hr
  refine ⟨H, p, G, L, hp, hL, hq, ?_⟩
  rw [← hm]
  exact hc

end JabinWang
