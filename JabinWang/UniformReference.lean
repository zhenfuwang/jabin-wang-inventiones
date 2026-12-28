import JabinWang.Theorem1Compact
import JabinWang.TorusFlux

/-!
# Theorem 1 with a uniform reference and a divergence-free external field
-/

namespace JabinWang

namespace UniformReference

open MeasureTheory Filter ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal

/-- The uniform reference meets the original all-exponents hypothesis. -/
theorem regular (d : ℕ) (t : ℝ) :
    TorusReference (fun _ (_ : Cell d) => 1) t 1 := by
  refine ⟨measurable_const, fun _ _ => rfl, by simp,
    ae_of_all _ fun _ => ae_of_all _ fun _ => le_rfl, ?_⟩
  intro p hp
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have ho : CellLpAt (fun _ : Cell d => 1) (ENNReal.ofReal p) 1 := by
    refine ⟨measurable_const, fun _ _ => rfl, memLp_const _, ?_⟩
    rw [eLpNorm_const' _ (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top]
    simp
  have hz : CellLpAt (fun _ : Cell d => 0) (ENNReal.ofReal p) 1 :=
    ⟨measurable_const, fun _ _ => rfl, memLp_const _, by simp⟩
  refine ⟨1, zero_le_one, ae_of_all _ fun _ => ⟨ho, 0, 0, ?_, ?_⟩⟩
  · intro j
    refine ⟨hz, fun ψ hψ => ?_⟩
    simp [hψ.integral_partial j]
  · exact fun _ => ⟨hz, fun _ _ => by simp⟩

variable {d : ℕ} {κ : KernelDistribution d}

/-- Smoothing the constant density preserves it at each scale, and the
negative Sobolev bound forces the resulting kernel action to vanish. -/
theorem kernel_zero (hκ : NegSobolev κ) (i : Fin d) (x : Cell d) :
    kernelConvolution κ i (fun _ => 1) x = 0 := by
  have hψ : PeriodicTest (fun _ : Cell d => (1 : ℝ)) :=
    ⟨contDiff_const, fun _ _ => rfl⟩
  have hz := hκ.test_bound i hψ
  simp [cellPartial] at hz
  have hone (n : ℕ) (y : Cell d) : smoothSeq volume (fun _ => 1) n y = 1 := by
    rw [smoothSeq, mollify, convolution_def]
    simp only [lsmul_apply, smul_eq_mul, mul_one, ContDiffBump.integral_normed]
  unfold kernelConvolution
  simp_rw [hone, hz]
  exact tendsto_const_nhds.limUnder_eq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {e : Fin d → E}

/-- The uniform stationary density solves the flux equation for any
diffusion coefficient and every admissible interaction kernel. -/
theorem flux (hκ : NegSobolev κ) (hF : BoundedDivergence F 0 e) (σ t : ℝ) :
    TorusFluxEquation κ F (fun _ _ => 1) e σ t := by
  intro ψ hψ η _ _
  have hdiv : (∑ j, ∫ x, ⟪F x, e j⟫ * cellPartial j ψ x ∂torusVolume d) = 0 := by
    simpa using (hF.distributional.externalField.divergence ψ hψ).symm
  have hflux (s : ℝ) :
      cellFluxAction (fun _ => 1) (torusVelocity κ F (fun _ _ => 1) e s) σ ψ = 0 := by
    simp only [cellFluxAction, torusVelocity, kernel_zero hκ, zero_smul,
      Finset.sum_const_zero, add_zero, one_mul, fun j => (hψ.partial j).integral_partial j,
      mul_zero, hdiv]
  simp [hflux]

variable {N : ℕ} {t σ σN : ℝ} {ρ : ℝ → (Fin N → Cell d) → ℝ}

theorem compact (ht : 0 < t) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F 0 e) (σ : ℝ) :
    CompactFluxEquation κ F (fun _ _ => 1) e σ t :=
  ((flux hk hF σ t).interior.spaceTime ht le_rfl (regular d t)
    (referenceExponent_mem d) hk hd e.orthonormal hF).compact

/-- The interaction can be compressible. The reference equation
follows from the divergence of the external field alone. -/
theorem estimate (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hle : σ ≤ σN)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F 0 e) (h : EntropySolution ρ e F 0 κ σN t) :
    Theorem1 ρ (fun _ _ => 1) e F 0 κ t σ σN 1 :=
  theorem1_compact hN ht hσ hle one_pos e hk hd hF (regular d t)
    (compact ht e hk hd hF σ) h

end UniformReference

end JabinWang
