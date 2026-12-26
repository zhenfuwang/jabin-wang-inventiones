import JabinWang.ParticleKL
import JabinWang.Theorem1Definition2

/-!
# The upper bound for extended relative entropy

The exponential multiplies the initial KL divergence, including when
that divergence is infinite. The other two terms are finite. When the
initial entropy is finite this is exactly the real upper bound.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {p : (Fin N → Cell d) → ℝ} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t c σ σN s b : ℝ}

/-- The initial trace supplied by the reference equation has bounded
logarithm, so initial relative entropy and absolute entropy are finite
simultaneously. -/
theorem ReferenceVersion.initial_kl (h : ReferenceVersion r v t c) (ht : 0 ≤ t)
    (hN : 0 < N) (hρ : ProbabilityData ρ t) :
    (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ ↔
      absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) ∧
    (particleKL (torusVolume d) (ρ 0) (r 0)).toReal =
      particleEntropy (torusVolume d) (ρ 0) (r 0) := by
  have h0 := left_mem_Icc.mpr ht
  have he : v 0 =ᵐ[torusVolume d] r 0 := ae_restrict_of_ae h.initial
  obtain ⟨C, hC⟩ := h.logBound
  rw [← particleKL_congr (ae_eq_refl (ρ 0)) he, ← particleEntropy_congr_reference _ h.initial]
  exact ⟨particleKL_finite_iff hN hρ.initial.1 hρ.initial.2 (h.pos h0) (h.density 0 h0).2
    (h.measurable h0) (hC 0 h0), (particleKL_formula hN hρ.initial.1 hρ.initial.2
      (ae_of_all _ (h.pos h0)) (h.density 0 h0).2).2⟩

theorem EntropyAt.kl (h : EntropyAt p (v s) b) (hN : 0 < N)
    (hv : TraceReference v t c) (hs : s ∈ Icc 0 t)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1) :
    particleKL (torusVolume d) p (v s) ≤ ENNReal.ofReal b := by
  obtain ⟨hi, he⟩ := particleKL_formula hN hp hm (ae_of_all _ (hv.pos hs)) (hv.density s hs).2
  rw [← ENNReal.ofReal_toReal (hi.mpr h.integrable), he]
  exact ENNReal.ofReal_le_ofReal h.bound

namespace FirstOrder

/-- The right hand side in Theorem 1 in the extended nonnegative reals. -/
noncomputable def extendedUpper (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (t σ σN c s : ℝ) : ℝ≥0∞ :=
  let M := coefficient ρ r f t σ σN c
  let k := kernelNorm κ
  ENNReal.ofReal (Real.exp (M * (k + k ^ 2) * s)) *
    (particleKL (torusVolume d) (ρ 0) (r 0) + 1 / N +
      ENNReal.ofReal (M * (1 + s * (1 + k ^ 2)) * |σ - σN|))

theorem coefficient_nonneg (hσ : 0 < σ) (hρ : ProbabilityData ρ t) :
    0 ≤ coefficient ρ r f t σ σN c := by
  have hE : 0 ≤ normalizedEntropy N (Measure.pi fun _ => torusVolume d) (ρ 0) := by
    rw [normalizedEntropy, ← (absoluteKL_formula hρ.initial.1 hρ.initial.2).2]
    exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 16)
    (constant_nonneg hσ hE (divergenceCost_nonneg ENNReal.toReal_nonneg))

theorem extendedUpper_infinite (h : particleKL (torusVolume d) (ρ 0) (r 0) = ∞) :
    extendedUpper ρ r κ f t σ σN c s = ∞ := by
  dsimp only [extendedUpper]
  rw [h, top_add, top_add,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']

theorem extendedUpper_eq (hN : 0 < N) (ht : 0 ≤ t) (hσ : 0 < σ) (hs : 0 ≤ s)
    (hv : ReferenceVersion r v t c) (hρ : ProbabilityData ρ t)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    extendedUpper ρ r κ f t σ σN c s = ENNReal.ofReal (upper ρ r κ f t σ σN c s) := by
  obtain ⟨hi, he⟩ := hv.initial_kl ht hN hρ
  have hM : 0 ≤ coefficient ρ r f t σ σN c := coefficient_nonneg hσ hρ
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hH := ENNReal.toReal_nonneg.trans_eq he
  dsimp only [extendedUpper, upper, entropyUpperBound]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hH (by positivity), ← he, ENNReal.ofReal_toReal (hi.mpr h0),
    ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_one]
  simp

end FirstOrder
end JabinWang
