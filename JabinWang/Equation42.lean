import JabinWang.SplitViscosity

/-!
# Equation (42) for the original kernels and the selected endpoint laws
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

/-- The common constant is independent of the kernel. There is only
one occurrence of N in it, in the initial entropy per particle. -/
theorem ComparisonTraces.equation42 (h : ComparisonTraces ρ q w e r v F f κ σ τ T c)
    (hb : SplitBalance ρ q w e r v κ f σ τ β T ((gradientMaximum r T).toReal / c) J)
    (hm : EntropyMajorant ρ r κ f T σ τ β c J M) :
    let K := frobeniusKernelNorm κ
    IntervalIntegrable (fun t => particleEntropy (torusVolume d) (ρ t) (r t)) volume 0 T ∧
    ∀ s ∈ Icc 0 T,
      particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N +
        β / 2 * fisherIntegral ρ w e r s ≤
        particleEntropy (torusVolume d) (ρ 0) (r 0) + M * (1 + s * (1 + K ^ 2)) * |σ-τ| +
        M * (K + K ^ 2) * ∫ t in (0:ℝ)..s,
          (particleEntropy (torusVolume d) (ρ t) (r t) + 1 / N) := by
  intro K
  refine ⟨hb.integrable,fun s ht => (hb.bound s ht).trans ?_⟩
  exact add_le_add
    (add_le_add le_rfl (hm.mismatch ht.1))
    (mul_le_mul_of_nonneg_right hm.interaction (h.shifted_integral_nonneg ht))

theorem ComparisonTraces.growth (h : ComparisonTraces ρ q w e r v F f κ σ τ T c)
    (hb : SplitBalance ρ q w e r v κ f σ τ β T ((gradientMaximum r T).toReal / c) J)
    (hm : EntropyMajorant ρ r κ f T σ τ β c J M)
    (hβ : 0 < β) (hs : s ∈ Icc 0 T) :
    let K := frobeniusKernelNorm κ
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N +
      β / 2 * fisherIntegral ρ w e r s + 1 / N ≤
      Real.exp (M * (K + K ^ 2) * s) *
        (particleEntropy (torusVolume d) (ρ 0) (r 0) + 1 / N +
          M * (1 + s * (1 + K ^ 2)) * |σ-τ|) := by
  intro K
  let P t := particleEntropy (torusVolume d) (ρ t) (r t) + 1 / N
  obtain ⟨hi,hb⟩ := h.equation42 hb hm
  have ha : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hu : uIcc 0 s ⊆ uIcc 0 T := by
    rwa [uIcc_of_le hs.1,uIcc_of_le (hs.1.trans hs.2)]
  have hp : IntervalIntegrable P volume 0 s :=
    (hi.mono_set hu).add intervalIntegrable_const
  have hM : 0 ≤ M := hm.nonneg
  have hK : 0 ≤ K := frobeniusKernelNorm_nonneg _
  refine le_trans ?_ (integral_gronwall_majorant_ae hs.1
    (by positivity : 0 ≤ M * (K + K ^ 2)) hp ?_)
  · unfold P
    linarith only [hb s hs]
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset ha h.particles.version.agree,
    ae_restrict_of_ae_restrict_of_subset ha h.reference.agree] with t ht hq hv
  have hL := hb t (ha ht)
  rw [← particleEntropy_congr_law _ hq,particleEntropy_congr_reference _ hv] at hL
  have he : M * (1 + t * (1 + K ^ 2)) * |σ-τ| ≤
      M * (1 + s * (1 + K ^ 2)) * |σ-τ| := by gcongr; exact ht.2
  have hF := mul_nonneg (div_nonneg hβ.le zero_le_two) (fisherIntegral_nonneg ρ w e r t)
  have hD := div_nonneg (h.defect.nonneg _ (ha ht)) (Nat.cast_nonneg (α := ℝ) N)
  unfold P
  linarith only [hL,he,hF,hD]
theorem Equation41.majorant (h : Equation41 ρ q w e r v F f κ σ τ T c)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hβ : 0 < β) (hle : β ≤ τ) :
    ∃ J, SplitBalance ρ q w e r v κ f σ τ β T ((gradientMaximum r T).toReal / c) J ∧
      EntropyMajorant ρ r κ f T σ τ β c J (splitConstant ρ r f T β c) := by
  obtain ⟨W,U,B,hs⟩ := frobenius_split hk hd
  obtain ⟨hM,h₀,h₁,h₂,_,_⟩ := equation42Constant_spec d β (initialBoltzmann ρ / N)
    (divergenceSize f) c (gradientMaximum r T).toReal (curvatureRate r T).toReal
  exact ⟨_,h.balance hs.toKernelSplit hs.nonneg hβ hle,hM,fun _ => ⟨h₀,h₁,h₂⟩,
    hs.coefficient ρ r f T hβ h.reference.positive⟩

/-- The common constant is independent of the kernel. There is only
one occurrence of N in it, in the initial entropy per particle. -/
theorem Equation41.equation42 (h : Equation41 ρ q w e r v F f κ σ τ T c)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hβ : 0 < β) (hle : β ≤ τ) :
    let M := splitConstant ρ r f T β c
    let K := frobeniusKernelNorm κ
    IntervalIntegrable (fun t => particleEntropy (torusVolume d) (ρ t) (r t)) volume 0 T ∧
    ∀ s ∈ Icc 0 T,
      particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N +
        β / 2 * fisherIntegral ρ w e r s ≤
        particleEntropy (torusVolume d) (ρ 0) (r 0) + M * (1 + s * (1 + K ^ 2)) * |σ-τ| +
        M * (K + K ^ 2) * ∫ t in (0:ℝ)..s,
          (particleEntropy (torusVolume d) (ρ t) (r t) + 1 / N) := by
  obtain ⟨_,hb,hm⟩ := h.majorant hk hd hβ hle
  exact h.toComparisonTraces.equation42 hb hm

theorem Equation41.growth (h : Equation41 ρ q w e r v F f κ σ τ T c)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hβ : 0 < β) (hle : β ≤ τ) (hs : s ∈ Icc 0 T) :
    let M := splitConstant ρ r f T β c
    let K := frobeniusKernelNorm κ
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N +
      β / 2 * fisherIntegral ρ w e r s + 1 / N ≤
      Real.exp (M * (K + K ^ 2) * s) *
        (particleEntropy (torusVolume d) (ρ 0) (r 0) + 1 / N +
          M * (1 + s * (1 + K ^ 2)) * |σ-τ|) := by
  obtain ⟨_,hb,hm⟩ := h.majorant hk hd hβ hle
  exact h.toComparisonTraces.growth hb hm hβ hs
end JabinWang
