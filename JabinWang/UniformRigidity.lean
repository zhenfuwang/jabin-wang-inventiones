import JabinWang.Proposition1Nine
import JabinWang.DivergenceFreeKernel

/-!
# Uniform initial data for incompressible interactions

The entropy and Fisher information vanish exactly. The conclusion
applies to any entropy solution, even for a nonzero distributional
kernel. It uses no uniqueness result for the underlying linear PDE.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {κ : KernelDistribution d} {σ σN t s : ℝ}

theorem DivergenceFreeKernel.frobenius_zero (hd : DivergenceFreeKernel κ) :
    frobeniusNegativeNorm (kernelDiv κ) = 0 :=
  le_antisymm (by simpa using hd.div_size.frobenius.norm_le) (frobeniusNegativeNorm_nonneg _)

theorem DivergenceFreeKernel.production_zero (hd : DivergenceFreeKernel κ) (σ : ℝ) :
    productionRate κ 0 σ = 0 := by
  simp [productionRate, hd.frobenius_zero, divergenceSize]

variable {E : Type*} [NormedAddCommGroup E] {ρ : ℝ → (Fin N → Cell d) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E} {F : Cell d → E}

theorem EntropyFisherBound.uniform (h : EntropyFisherBound ρ w κ 0 σ σN s)
    (hσ : 0 < σN) (hd : DivergenceFreeKernel κ)
    (hi : ρ 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] fun _ => 1)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ ρ s x)
    (hm : (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1) :
    (ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] fun _ => 1) ∧ totalFisher ρ w s = 0 := by
  have h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) = 0 := by
    unfold absoluteKL
    rw [densityKL_congr hi (ae_eq_refl _)]
    simp [densityKL]
  dsimp only [EntropyFisherBound] at h
  rw [h0, hd.production_zero, mul_zero, ENNReal.ofReal_zero, add_zero,
    nonpos_iff_eq_zero, add_eq_zero_iff_of_nonneg (zero_le _) (zero_le _)] at h
  exact ⟨(densityKL_eq_zero_iff hp (ae_of_all _ fun _ => zero_le_one) hm (by simp)).mp h.1,
    (mul_eq_zero.mp h.2).resolve_left (ENNReal.ofReal_pos.mpr (half_pos hσ)).ne'⟩

variable [InnerProductSpace ℝ E]

theorem ClosedEntropySolution.uniform (h : ClosedEntropySolution ρ w e F 0 κ σN t)
    (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (hF : BoundedDivergence F 0 e)
    (hi : ρ 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] fun _ => 1) (hs : s ∈ Icc 0 t) :
    (ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] fun _ => 1) ∧ totalFisher ρ w s = 0 :=
  (h.energy hσ le_rfl he hk hd.div_mem hF hs).uniform hσ hd hi
    (ae_of_all _ (h.nonneg s)) (h.mass s hs)

theorem CompactEntropySolution.uniform (h : CompactEntropySolution ρ w e F 0 κ σN t)
    (hσ : 0 < σN) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (hF : BoundedDivergence F 0 e)
    (hi : ρ 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] fun _ => 1) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      (ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] fun _ => 1) ∧ totalFisher ρ w s = 0 := by
  filter_upwards [h.energy hσ le_rfl he hk hd.div_mem hF, h.probability] with s hs hp
  exact hs.uniform hσ hd hi hp.1 hp.2

end JabinWang
