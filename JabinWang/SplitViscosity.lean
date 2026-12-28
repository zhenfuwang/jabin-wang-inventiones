import JabinWang.SplitConstant
import JabinWang.Equation41
import JabinWang.EntropyRescale
import JabinWang.RelativeSemicontinuity

/-!
# Bounding the viscosity error and the entropy integral in (42)
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder
variable {R A G J K : ℝ}

/-- The scalar bounds used to pass from (41) to (42). Different
concentration estimates can supply different costs J. -/
structure EntropyMajorant (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (T σ τ β c J M : ℝ) : Prop where
  nonneg : 0 ≤ M
  viscosity : σ ≠ τ →
    2 * (initialBoltzmann ρ / N) / β ≤ M ∧
    2 * ((gradientMaximum r T).toReal / c) ^ 2 + 2 * divergenceSize f / β ≤ M ∧
    1 / β ^ 2 ≤ M
  interaction : J ≤ M * (frobeniusKernelNorm κ + frobeniusKernelNorm κ ^ 2)

theorem lemma2Coefficient_majorant (h : EntropyMajorant ρ r κ f T σ τ β c J M)
    (hne : σ ≠ τ) (hs : 0 ≤ s) :
    lemma2Coefficient N (initialBoltzmann ρ) κ f β ((gradientMaximum r T).toReal / c) s * s ≤
      M * (1 + s * (1 + frobeniusKernelNorm κ ^ 2)) := by
  have hM := h.nonneg
  obtain ⟨h₀,h₁,h₂⟩ := h.viscosity hne
  rcases hs.eq_or_lt with h | h
  · subst s
    simpa using hM
  have hd := frobeniusNegativeNorm_nonneg (kernelDiv κ)
  have hk : frobeniusNegativeNorm (kernelDiv κ) ≤ frobeniusKernelNorm κ :=
    le_add_of_nonneg_left (frobeniusNegativeNorm_nonneg _)
  have hx : (1 / β ^ 2) * frobeniusNegativeNorm (kernelDiv κ) ^ 2 ≤
      M * frobeniusKernelNorm κ ^ 2 :=
    mul_le_mul h₂ (pow_le_pow_left₀ hd hk 2) (sq_nonneg _) hM
  rw [lemma2Coefficient_mul h]
  unfold fisherBudget
  calc
    _ = 2 * (initialBoltzmann ρ / N) / β +
        s * ((2 * ((gradientMaximum r T).toReal / c) ^ 2 + 2 * divergenceSize f / β) +
          (1 / β ^ 2) * frobeniusNegativeNorm (kernelDiv κ) ^ 2) := by ring
    _ ≤ M + s * (M + M * frobeniusKernelNorm κ ^ 2) :=
      add_le_add h₀ (mul_le_mul_of_nonneg_left (add_le_add h₁ hx) hs)
    _ = _ := by ring

theorem EntropyMajorant.mismatch (h : EntropyMajorant ρ r κ f T σ τ β c J M)
    (hs : 0 ≤ s) :
    lemma2Coefficient N (initialBoltzmann ρ) κ f β ((gradientMaximum r T).toReal / c) s * s *
        |σ-τ| ≤ M * (1 + s * (1 + frobeniusKernelNorm κ ^ 2)) * |σ-τ| := by
  rcases eq_or_ne σ τ with he | he
  · simp [he]
  exact mul_le_mul_of_nonneg_right (lemma2Coefficient_majorant h he hs) (abs_nonneg _)

theorem ComparisonTraces.shifted_integral_nonneg (h : ComparisonTraces ρ q w e r v F f κ σ τ T c)
    (hs : s ∈ Icc 0 T) :
    0 ≤ ∫ t in (0:ℝ)..s, (particleEntropy (torusVolume d) (ρ t) (r t) + 1 / N) := by
  obtain ⟨_,htr⟩ := h.particles.traces
  have hx : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  refine intervalIntegral.integral_nonneg_of_ae_restrict hs.1 ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hx h.particles.version.agree,
    ae_restrict_of_ae_restrict_of_subset hx h.reference.agree,
    ae_restrict_mem measurableSet_Icc] with t ha hb ht
  rw [particleEntropy_congr_law _ ha,← particleEntropy_congr_reference _ hb]
  have hn := particleEntropy_nonneg (htr.nonneg t) (htr.mass t (hx ht))
    (h.reference.pos (hx ht)) (h.reference.density t (hx ht)).2
    (htr.reference_endpoint h.reference.toTraceReference (hx ht)).integrable_log_ratio
  exact add_nonneg hn (by positivity)
end JabinWang
