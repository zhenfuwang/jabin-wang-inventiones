import JabinWang.Equation42
import JabinWang.KLUpper

/-!
# Theorem 1 by the separate estimates of Section 2.6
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

/-- The finite quantitative result along the route of the paper.
The same representatives work for every positive diffusion floor
up to the particle diffusivity. In particular β can be set to σ when
the particle diffusivity dominates the reference diffusivity. -/
theorem theorem1_split (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (ha : curvatureRate r T ≠ ⊤) :
    ∃ q w v, Equation41 ρ q w e r v F f κ σ τ T c ∧
      ∀ β, 0 < β → β ≤ τ →
        let M := splitConstant ρ r f T β c
        let K := frobeniusKernelNorm κ
        ∀ s ∈ Icc 0 T,
          particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N +
              β / 2 * fisherIntegral ρ w e r s + 1 / N ≤
            Real.exp (M * (K + K ^ 2) * s) *
              (particleEntropy (torusVolume d) (ρ 0) (r 0) + 1 / N +
                M * (1 + s * (1 + K ^ 2)) * |σ-τ|) := by
  obtain ⟨q,w,v,h⟩ := equation41 hN hT hτ e hk hd hF h0 hsol hc
    (hr.data (referenceExponent_mem d)).1 heq ha
  exact ⟨q,w,v,h,fun _ hβ hl _ hs => h.growth hk hd hβ hl hs⟩

theorem ComparisonTraces.kl (h : ComparisonTraces ρ q w e r v F f κ σ τ T c)
    (hb : SplitBalance ρ q w e r v κ f σ τ β T ((gradientMaximum r T).toReal / c) J)
    (hm : EntropyMajorant ρ r κ f T σ τ β c J M) (hN : 0 < N)
    (hβ : 0 < β) (hs : s ∈ Icc 0 T) :
    let K := frobeniusKernelNorm κ
    particleKL (torusVolume d) (q s) (v s) + 1 / N ≤
      ENNReal.ofReal (Real.exp (M * (K + K ^ 2) * s)) *
        (particleKL (torusVolume d) (ρ 0) (r 0) + 1 / N +
          ENNReal.ofReal (M * (1 + s * (1 + K ^ 2)) * |σ-τ|)) := by
  intro K
  obtain ⟨_,htr⟩ := h.particles.traces
  have hi := (htr.reference_endpoint h.reference.toTraceReference hs).integrable_log_ratio
  have hp := ae_of_all (Measure.pi fun _ : Fin N => torusVolume d) (htr.nonneg s)
  have hv := ae_of_all (torusVolume d) (h.reference.pos hs)
  obtain ⟨hf,hk'⟩ := particleKL_formula hN hp (htr.mass s hs) hv (h.reference.density s hs).2
  have ha := (h.reference.initial_kl (hs.1.trans hs.2) hN h.gradient.probability).2
  have hE := h.growth hb hm hβ hs
  have hF := mul_nonneg (div_nonneg hβ.le zero_le_two) (fisherIntegral_nonneg ρ w e r s)
  have hD := div_nonneg (h.defect.nonneg _ hs) (Nat.cast_nonneg (α := ℝ) N)
  have hM : 0 ≤ M := hm.nonneg
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hpos := hs.1
  have hA := ENNReal.toReal_nonneg.trans_eq ha
  have hB := ENNReal.toReal_nonneg.trans_eq hk'
  have he : particleEntropy (torusVolume d) (q s) (v s) + 1 / N ≤
      Real.exp (M * (K + K ^ 2) * s) *
        (particleEntropy (torusVolume d) (ρ 0) (r 0) + 1 / N +
          M * (1 + s * (1 + K ^ 2)) * |σ-τ|) := by linarith only [hE,hD,hF]
  have hu := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add hB (by positivity),ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add hA (by positivity),
    ← hk',ENNReal.ofReal_toReal (hf.mpr hi),← ha,ENNReal.ofReal_div_of_pos hn,ENNReal.ofReal_one,
    ENNReal.ofReal_natCast] at hu
  exact hu.trans (mul_le_mul' le_rfl (add_le_add (add_le_add ENNReal.ofReal_toReal_le le_rfl) le_rfl))

theorem Equation41.kl (h : Equation41 ρ q w e r v F f κ σ τ T c)
    (hN : 0 < N) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hβ : 0 < β) (hle : β ≤ τ) (hs : s ∈ Icc 0 T) :
    let M := splitConstant ρ r f T β c
    let K := frobeniusKernelNorm κ
    particleKL (torusVolume d) (q s) (v s) + 1 / N ≤
      ENNReal.ofReal (Real.exp (M * (K + K ^ 2) * s)) *
        (particleKL (torusVolume d) (ρ 0) (r 0) + 1 / N +
          ENNReal.ofReal (M * (1 + s * (1 + K ^ 2)) * |σ-τ|)) := by
  obtain ⟨_,hb,hm⟩ := h.majorant hk hd hβ hle
  exact h.toComparisonTraces.kl hb hm hN hβ hs
end JabinWang
