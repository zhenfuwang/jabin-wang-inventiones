import JabinWang.SkewConstruction
import JabinWang.Theorem1Skew

/-!
# Theorem 1 on the constructed law without another choice of traces
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p : Config N d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ}
  {K θ ξ β : ℝ}

variable {l : ℝ × Cell d → ℝ}

open RoughReference FirstOrder
variable {M L ξ₀ C₀ R₀ : ℝ}

open SingularFlow

/-- The law is fixed before the reference. For every admissible reference
the original law itself realizes the two estimates on the entire interval. -/
theorem Selected.compare (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A q q w e F f κ τ T) (hc : 0 < c)
    (hr : W1Reference r T c B C) (heq : ReferenceEquation A κ F r e σ T)
    (hv : Uniform A r v e F f κ T σ c B C) :
    Comparison A q q w r v e F f κ T σ τ c := by
  have hτ := hσ.trans_le hle
  have hs := h.toClosedSolution hτ e.orthonormal (kernelSplit_chosen hk hd) hF
  have hu := h.conclusions hN hT hτ e hk hd hF hc hr heq hv.toReferenceVersion
  have hb := (((hu.initial hσ).original hle).2)
  exact ⟨hv.toReferenceVersion,⟨_,_,hv.regularity,hv.selected⟩,hv.equation,hv.full,
    h.version,hs.toSolution,hs,extendedUpper_congr hv.toReferenceVersion h.version,
    hu.quadratic,uniformEstimate_of_bound hv.toReferenceVersion hT hN hσ hc
      hs.toProbabilityData (intrinsic hr) hb,hb,
    fun _ => ⟨h,h.strong_initial hN hT hτ e hk hd hF,hu⟩⟩

theorem Constructed.compare (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Constructed A p q w e F f κ τ T) (hc : 0 < c)
    (hr : W1Reference r T c B C) (heq : ReferenceEquation A κ F r e σ T) :
    ∃ v, Comparison A q q w r v e F f κ T σ τ c ∧
      particleKL (torusVolume d) (q 0) (r 0) ≠ ⊤ := by
  obtain ⟨v,hv⟩ := uniform hT hc e hk hd hF hr heq
  exact ⟨v,h.selected.compare hN hT hσ hle e hk hd hF hc hr heq hv,
    (hv.toReferenceVersion.initial_kl hT.le hN h.toProbabilityData).1.mpr
      h.selected.prepared.initial⟩

theorem Constructed.compare_sobolev (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Constructed A p q w e F f κ τ T) (hc : 0 < c)
    {S : Set ℝ} (hr : TorusReference r T c S) (hp : referenceExponent d ∈ S)
    (heq : ReferenceEquation A κ F r e σ T) :
    ∃ v, TorusReference v T c S ∧ Comparison A q q w r v e F f κ T σ τ c ∧
      particleKL (torusVolume d) (q 0) (r 0) ≠ ⊤ := by
  obtain ⟨_,hr'⟩ := SingularFlow.of_exponent hr hp
  obtain ⟨v,hv,hi⟩ := h.compare hN hT hσ hle e hk hd hF hc hr' heq
  exact ⟨v,hv.reference.torus hT.le hr,hv,hi⟩

end Skew

end

end JabinWang
