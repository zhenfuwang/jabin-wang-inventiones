import JabinWang.DelortEnvelope

/-!
# The instantaneous interaction estimate in the variables of (43)

Changing from the tensor reference measure to the particle law
preserves the signed pair average and absolute integrability. The
signed bound vanishes with the norm of the interaction.
-/

namespace JabinWang.Inviscid
open MeasureTheory Real FirstOrder

variable {d N : ℕ} {K : Fin d → Cell d → ℝ} {D r : Cell d → ℝ} {s : Fin d → Cell d → ℝ}
  {A B L : ℝ} {ρ : (Fin N → Cell d) → ℝ}

theorem PairBounds.spatial (h : PairBounds K D r s A L B) (hr : ScoreSlice r s)
    (hk : IntegrableKernel K D) (hN : 0 < N)
    (he : EntropyEndpoint (Measure.pi fun _ => torusVolume d) ρ (productDensity N r))
    (hm : (∫ x, ρ x ∂Measure.pi fun _ => torusVolume d) = 1) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    let V := meanInteraction (fluctuation K D r s) (N := N)
    let H := particleEntropy (torusVolume d) ρ r
    let M := coefficient d B * (A + L)
    Integrable (fun x => ρ x * V x) m ∧
    (∫ x, ρ x * |V x| ∂m) / N ≤ (M + 1) * (H + 3 / N) ∧
    |(∫ x, ρ x * V x ∂m) / N| ≤ M * (H + 1 / N) := by
  intro m V H M
  haveI := hr.probability
  let f := fun x => ρ x / productDensity N r x
  let μ := Measure.pi (fun _ : Fin N => law r)
  have hn := integral_productDensity N hr.mass
  have ht : m.withDensity (fun x => ENNReal.ofReal (productDensity N r x)) = μ :=
    withDensity_productDensity N hr.nonneg hr.measurable hr.mass
  have hf : FiniteEntropyDensity μ f := ht ▸ finiteEntropyDensity_ratio he.nonneg
    he.reference_nonneg hm hn he.support he.integrable_log_ratio
  have hh : normalizedEntropy N μ f = H := by
    rw [← ht]
    exact normalizedEntropy_ratio_eq he.reference_nonneg hn he.support
  have hx (u : (Fin N → Cell d) → ℝ) :
      (∫ x, f x * u x ∂μ) = (∫ x, ρ x * u x ∂m) ∧
      (Integrable (fun x => f x * u x) μ ↔ Integrable (fun x => ρ x * u x) m) := by
    rw [← ht]
    exact ratio_change he.reference_nonneg hn he.support u
  obtain ⟨φ, g, C, heq, hmφ, hc, hg, hb, hlp, hC, hle⟩ := h.envelope hr hk
  have hM : 0 ≤ M := mul_nonneg (coefficient_pos d h.growth).le (add_nonneg h.velocity h.divergence)
  have h₀ : 0 ≤ exp 1 ^ 2 * C := by positivity
  change 16 * exp 1 ^ 2 * C ≤ M at hle
  have ha : 8 * exp 1 ^ 2 * C ≤ M + 1 := by linarith only [hle, h₀]
  have h₁ := absolute_pair_of_growth hf hN hmφ hc hg hb hlp hC (by positivity) ha
  have h₂ := abs_pairAverage_le_of_growth hf hN hmφ hc hg hb hlp hC
  have hv : (meanInteraction φ (N := N)) = V := funext (heq N)
  unfold pairAverage at h₂
  rw [hv, hh] at h₁ h₂
  refine ⟨(hx V).2.mp h₁.1, ?_, ?_⟩
  · rw [← (hx (fun x => |V x|)).1]
    exact h₁.2
  rw [← (hx V).1]
  refine h₂.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hle
    (add_nonneg (show 0 ≤ H from hh ▸ hf.normalizedEntropy_nonneg N) (by positivity))))
  have hp := hf.normalizedEntropy_nonneg N
  rw [hh] at hp
  simp only [div_eq_mul_inv]
  linarith only [mul_nonneg h₀ hp]

end JabinWang.Inviscid
