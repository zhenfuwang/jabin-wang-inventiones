import JabinWang.ComparisonKL

/-!
# The Section 2.6 estimate for extended relative entropy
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

noncomputable def splitUpper (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (r : ℝ → Cell d → ℝ) (κ : KernelDistribution d) (f : Cell d → ℝ)
    (T σ τ β c s : ℝ) : ℝ≥0∞ :=
  shiftedKLUpper ρ r κ σ τ (splitConstant ρ r f T β c) s

theorem splitUpper_infinite (h : particleKL (torusVolume d) (ρ 0) (r 0) = ∞) :
    splitUpper ρ r κ f T σ τ β c s = ∞ :=
  shiftedKLUpper_infinite h

theorem theorem1_split_shifted (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : TorusReferenceData r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) (ha : curvatureRate r T ≠ ⊤) :
    ShiftedKL ρ r e F f κ σ τ T c (fun β => splitConstant ρ r f T β c) := by
  obtain ⟨G,hG⟩ := SingularFlow.first_order hr
  apply shiftedKL_of_comparison hN hT e hk hF hc hG heq hsol
  intro h0
  obtain ⟨q,w,v,h⟩ := equation41 hN hT hτ e hk hd hF h0 hsol hc hr heq ha
  exact ⟨q,w,v,h.toComparisonTraces,fun _ hβ hle => h.majorant hk hd hβ hle⟩

/-- All times for the selected laws, including infinite initial
relative entropy. Only the exponent used for Sobolev embedding
and the rate entering the displayed coefficient are required. -/
theorem theorem1_split_closed (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : TorusReferenceData r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) (ha : curvatureRate r T ≠ ⊤) :
    ∃ v q, ReferenceVersion r v T c ∧ ParticleVersion ρ q T ∧
      EntropySolution q e F f κ τ T ∧ (∀ s x, 0 ≤ q s x) ∧
      (∀ s ∈ Icc 0 T, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1) ∧
      ∀ β, 0 < β → β ≤ τ → ∀ s ∈ Icc 0 T,
        particleKL (torusVolume d) (q s) (v s) + 1 / N ≤ splitUpper ρ r κ f T σ τ β c s := by
  obtain ⟨v,q,hv,hq,hs,hp,hm,hb,_⟩ :=
    theorem1_split_shifted hN hT hτ e hk hd hF hc hr heq hsol ha
  exact ⟨v,q,hv,hq,hs,hp,hm,hb⟩

/-- The theorem in the paper's two kernel norms on the given densities. -/
theorem theorem1_split_kl (hN : 0 < N) (hT : 0 < T) (hβ : 0 < β) (hle : β ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hc : 0 < c) (hr : TorusReference r T c) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) (ha : curvatureRate r T ≠ ⊤) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      particleKL (torusVolume d) (ρ s) (r s) + 1 / N ≤ splitUpper ρ r κ f T σ τ β c s := by
  exact (theorem1_split_shifted hN hT (hβ.trans_le hle) e hk hd hF hc
    (hr.data (referenceExponent_mem d)).1 heq hsol ha).ae hβ hle
end JabinWang
