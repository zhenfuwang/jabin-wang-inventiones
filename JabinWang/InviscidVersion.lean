import JabinWang.Theorem2Essential
import JabinWang.ParticleSelection

/-!
# Probability representatives in the vanishing viscosity regime

Changing the density on exceptional time slices preserves both forms
of the equation and the same gradient witness. Estimate (15) gives
uniform integrability of the densities even at zero diffusivity.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {τ t A L : ℝ}

theorem DelortEquation.congr (h : DelortEquation ρ e F K τ t)
    (hv : ParticleVersion ρ q t) : DelortEquation q e F K τ t := by
  unfold DelortEquation
  dsimp only [jointVolume]
  rw [← hv.law le_rfl]
  intro ψ hψ hc
  have he : (∫ x, q 0 x * ψ (0, x) ∂Measure.pi fun _ => torusVolume d) =
      ∫ x, ρ 0 x * ψ (0, x) ∂Measure.pi fun _ => torusVolume d :=
    integral_congr_ae (hv.initial.symm.mul (ae_eq_refl _))
  rw [he]
  exact h ψ hψ hc

omit [InnerProductSpace ℝ E] in
theorem EnergyPath.congr (h : EnergyPath ρ w f D τ t)
    (hv : ParticleVersion ρ q t) : EnergyPath q w f D τ t := by
  refine ⟨h.toProbabilityData.congr hv, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hv.agree, h.dissipation] with s hs he hd
  dsimp only [FunctionDissipation, absoluteKL] at hd ⊢
  rw [densityKL_congr he (ae_eq_refl _), densityKL_congr hv.initial (ae_eq_refl _),
    hv.totalFisher hs.2, hv.law hs.2] at hd
  exact hd

theorem WeakSolution.congr (h : WeakSolution ρ w e F f K D A τ t)
    (hv : ParticleVersion ρ q t) : WeakSolution q w e F f K D A τ t := by
  refine ⟨h.toEnergyPath.congr hv, ?_, fun hτ =>
    ⟨(h.gradient hτ).1.congr hv, (h.gradient hτ).2⟩⟩
  rcases h.equation with ha | ⟨ho, hd⟩
  · exact Or.inl (ha.congr hv)
  exact Or.inr ⟨ho, hd.congr hv⟩

theorem EnergyPath.uniform (h : EnergyPath ρ w f D τ t) (hd : 0 < d) (hτ : 0 ≤ τ)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) :
    UniformParticleEntropy ρ t := by
  let B := absoluteKL (jointVolume N d) (ρ 0) +
    ENNReal.ofReal (N * t * (divergenceSize f + L))
  have hB : B ≠ ∞ := ENNReal.add_ne_top.mpr ⟨h0, ENNReal.ofReal_ne_top⟩
  refine ⟨B.toReal, ?_⟩
  filter_upwards [h.probability, ae_restrict_mem measurableSet_Icc,
    estimate15_essential hd hτ hF hk h] with s hp hs he
  have hb : absoluteKL (jointVolume N d) (ρ s) ≤ B :=
    (le_self_add.trans he).trans <| add_le_add le_rfl <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg N))
        (add_nonneg ENNReal.toReal_nonneg hk.div_nonneg)
  have hf := absoluteKL_formula hp.1 hp.2
  exact ⟨hf.1.mp (ne_top_of_le_ne_top hB hb), hf.2.symm.trans_le (ENNReal.toReal_mono hB hb)⟩

end JabinWang.Inviscid
