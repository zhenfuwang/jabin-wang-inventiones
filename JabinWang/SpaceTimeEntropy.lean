import JabinWang.Definition2
import JabinWang.EntropyTimeIntegrable

/-!
# Space-time integrability of the particle density and its entropy

The entropy inequality bounds a signed integral on each good time slice.
The exponential tangent inequality controls the negative part uniformly.
Fubini's integrability criterion then applies on the full space-time slab.
-/

namespace JabinWang
open MeasureTheory Set

private theorem integral_norm_mul_log_le {Y : Type*} [MeasurableSpace Y]
    {m : Measure Y} [IsProbabilityMeasure m] {p : Y → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hi : Integrable (fun x => p x * Real.log (p x)) m) :
    (∫ x, ‖p x * Real.log (p x)‖ ∂m) ≤ ‖logPairing m p p‖ + 2 := by
  have h (x : Y) : ‖p x * Real.log (p x)‖ ≤ p x * Real.log (p x) + 2 := by
    have he := mul_le_entropy_exp (hp x) 0 zero_lt_one
    simp only [mul_zero, Real.log_one, zero_sub, Real.exp_zero, div_one] at he
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [he, hp x]
  have hc : Integrable (fun _ : Y => (2 : ℝ)) m := integrable_const _
  refine (integral_mono hi.norm (hi.add'' hc) h).trans ?_
  rw [integral_add hi hc, integral_const, measureReal_univ_eq_one, one_smul]
  exact add_le_add_right (Real.le_norm_self _) _

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d N : ℕ} {ν : Measure X} [IsProbabilityMeasure ν]
  {ρ : ℝ → (Fin N → X) → ℝ} {r : ℝ → X → ℝ} {u : Fin N → ℝ × (Fin N → X) → E}
  {e : Fin d → E} {P : ℝ → InteractionFields X d}
  {R : ReferenceEquation X E} {T : LiouvilleTests X E N d}
  {drift : ℝ → TestData (Fin N → X) E N → ℝ} {δ : ℝ → ℝ}
  {t β σ σN K D G : ℝ}

/-- Mass conservation and entropy dissipation imply absolute integrability
in time and space, without any regularity assumption at exceptional times. -/
theorem EntropySolutionOnTests.spaceTime
    (h : EntropySolutionOnTests ν ρ u σN t T drift R.divF δ)
    (hβ : 0 < β) (hσ : β ≤ σN) (hD : 0 ≤ D) (he : Orthonormal ℝ e)
    (hP : ∀ s ∈ Icc 0 t, (P s).FirstOrderBounds K G)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hdata : ∀ᵐ s ∂volume.restrict (Icc 0 t), ReferenceAndKernel ν ρ r u e P R σ s (δ s)) :
    let m := Measure.pi (fun _ : Fin N => ν)
    let μ := (volume.restrict (Ioc 0 t)).prod m
    Integrable (Function.uncurry ρ) μ ∧
      Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2)) μ := by
  intro m μ
  dsimp only [μ]
  rw [restrict_Ioc_eq_restrict_Icc]
  constructor
  · refine (integrable_prod_iff h.measurable.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact integrable_of_integral_eq_one (h.mass s hs)
    · refine (integrable_const (1 : ℝ)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simpa only [Function.uncurry_apply_pair, Real.norm_of_nonneg (h.nonneg _ _)] using
        (h.mass s hs).symm
  · have hm := (h.measurable.mul h.measurable.log).stronglyMeasurable
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨h.entropy, ?_⟩
    let C := logPairing m (ρ 0) (ρ 0) + N * t * ((d * K) ^ 2 / (2 * β) + D)
    refine Integrable.of_bound hm.norm.integral_prod_right'.aestronglyMeasurable (C + 2) ?_
    filter_upwards [h.entropy, h.particle, h.dissipation, hdata, ae_restrict_mem measurableSet_Icc]
      with s hent hu hd hk hs
    have hb := entropy_bound_of_dissipation hs hβ hσ hD he h.measurable h.nonneg h.mass hP
      hent hu hk.empirical hk.empirical_div hk.external hd hdiv
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_norm_mul_log_le (h.nonneg s) hent).trans (add_le_add_right hb 2)

end JabinWang
