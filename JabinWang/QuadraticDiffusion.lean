import JabinWang.WeakFieldStep

/-!
# A quadratic error for unequal diffusivities

After the integration by parts in (30), the Laplacian contribution
equals a pairing of the relative score with the reference score.
Absorb it with half the particle diffusion. The error then uses only
the reference energy, with no absolute entropy or divergence bound.
-/

namespace JabinWang
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {N : ℕ} {μ : Measure Ω} {u v : Fin N → Ω → E}
  {L σ σN β : ℝ}

/-- The Laplacian ratio is a relative score pairing. -/
theorem scoreCross_relative (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ) :
    scoreCross μ (u - v) v = scoreCross μ u v - scoreEnergy μ v := by
  unfold scoreCross scoreEnergy
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, inner_sub_left, real_inner_self_eq_norm_sq]
  exact integral_sub (integrable_score_inner (hu i) (hv i))
    ((hv i).integrable_norm_pow (p := 2) (by decide))

/-- The reference diffusivity can be on either side of the particle
diffusivity. The sign of the cross term is retained until Young's
inequality is applied. -/
theorem diffusion_quadratic (hu : ∀ i, MemLp (u i) 2 μ) (hv : ∀ i, MemLp (v i) 2 μ)
    (hibp : L = scoreEnergy μ v - scoreCross μ u v) (hσN : 0 < σN) (hβ : β ≤ σN / 2) :
    -σ * L + σN * scoreCross μ u v - σN * scoreEnergy μ u ≤
      -β * scoreEnergy μ (u - v) + (σ - σN) ^ 2 / (2 * σN) * scoreEnergy μ v := by
  have hy := scoreCross_young (a := u - v) (b := fun i x => (σ - σN) • v i x)
    hσN (fun i => (hu i).sub (hv i)) (fun i => (hv i).const_smul _)
  have he : scoreEnergy μ (fun i x => (σ - σN) • v i x) = (σ - σN) ^ 2 * scoreEnergy μ v := by
    simp only [scoreEnergy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul, mul_sum]
  have hx : scoreCross μ (u - v) (fun i x => (σ - σN) • v i x) =
      (σ - σN) * scoreCross μ (u - v) v := by
    simp only [scoreCross, real_inner_smul_right, integral_const_mul, mul_sum]
  rw [he, hx, scoreCross_relative hu hv, ← neg_sub (scoreEnergy μ v) (scoreCross μ u v), ← hibp,
    mul_div_right_comm] at hy
  have hh := mul_le_mul_of_nonneg_right hβ (scoreEnergy_nonneg μ (u - v))
  linarith only [hy, hh, congrArg (σN * ·) (score_completion hu hv hibp)]

/-- Per-particle error per unit time for a bound L on each reference
score. This vanishes exactly when the diffusivities agree or L is zero,
assuming positive particle diffusion. -/
noncomputable def viscosityRate (σ σN L : ℝ) : ℝ :=
  (σ - σN) ^ 2 / (2 * σN) * L ^ 2

theorem viscosityRate_nonneg (σ L : ℝ) (hσN : 0 < σN) : 0 ≤ viscosityRate σ σN L := by
  unfold viscosityRate
  positivity

/-- Lemma 2 with a quadratic diffusivity error. -/
theorem WeakFieldStep.quadratic [SigmaFinite μ] {ρ r : ℝ → Ω → ℝ} {a b w : Fin N → ℝ × Ω → E}
    {I : ℝ → ℝ} {s D : ℝ} {J : WeakIntegrals}
    (h : WeakFieldStep μ ρ r a b w I σ σN s D J)
    (h₀ : EntropyEndpoint μ (ρ 0) (r 0)) (hN : 0 < N) (hs : 0 ≤ s)
    (hσN : 0 < σN) (hβ : β ≤ σN / 2)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 s, (∫ x, ρ q x ∂μ) = 1)
    (hb : ∀ i q, q ∈ Icc 0 s → ∀ x, ‖b i (q, x)‖ ≤ L) :
    normalizedRelativeEntropy N μ (ρ s) (r s) ≤
      normalizedRelativeEntropy N μ (ρ 0) (r 0) + viscosityRate σ σN L * s +
        ((∫ q in (0 : ℝ)..s, I q) -
          β * ∫ q in (0 : ℝ)..s, spatialFisher μ ρ (a - b) q) := by
  have hw := weak_entropy_balance h₀ h.endpoint h.dissipation h.test
  rw [h.interaction] at hw
  have hv := scoreEnergy_le_of_bound hs hm hρ hmass h.reference hb
  have hc : 0 ≤ (σ - σN) ^ 2 / (2 * σN) := by positivity
  have he := (diffusion_quadratic (σ := σ) h.particle h.reference h.by_parts hσN hβ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hc))
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine hw.trans ((add_le_add le_rfl (div_le_div_of_nonneg_right he hn.le)).trans_eq ?_)
  rw [← (scoreEnergy_sub_eq_integral_spatialFisher hs hm hρ h.particle h.reference).1]
  unfold viscosityRate
  field_simp
  ring

end JabinWang
