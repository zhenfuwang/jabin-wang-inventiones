import JabinWang.SkewEndpoint
import JabinWang.ComparisonLaw

/-!
# Signed production and logarithmic pairing for a common skew velocity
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
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ}
  {K θ ξ β : ℝ}

variable {l : ℝ × Cell d → ℝ}

open RoughReference FirstOrder
variable {M L ξ₀ C₀ R₀ : ℝ}

open SingularFlow

theorem Selected.curve_balance (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T)
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (hc : 0 < c)
    (heq : ReferenceEquation A κ F (Function.curry p) e σ T) :
    IntegralBalance (curve q (entropyCeiling q w f κ τ) (Function.curry p))
      (relativeRate q w e (kernelMatrix hk hd) (kernelVector hk hd) p σ τ) T := by
  have hu := h.terminal hN hT hτ e hk hd hF
  have hv := hp.regular hC
  obtain ⟨_,hq⟩ := h.traces
  have hy := RoughReference.rate (kernelSplit_chosen hk hd) e.orthonormal hv hc hC hT.le
    hu.probability hq.nonneg hu.score σ τ
  refine RoughReference.curve_balance hq hT.le hu.ceiling (hp.reference hc).toTraceReference hy ?_
  obtain ⟨_,hb⟩ := control e hv hC hF hk hd
  have hw := (heq.interior (selected_reference hp hC) hT.le).heat_balance
    hv hC e.orthonormal hF hk hd hb.locally_integrable hT
  exact ae_Icc_of_interior fun _ ht =>
    (h.path hN ht hτ e hk hd hF).identity hk hd hv hc hC hp.mass ht.2 hw hb

theorem Selected.balance (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T)
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (hc : 0 < c)
    (heq : ReferenceEquation A κ F (Function.curry p) e σ T) (hv : ReferenceVersion r v T c) :
    IntegralBalance (curve q (entropyCeiling q w f κ τ) v)
      (relativeRate q w e (kernelMatrix hk hd) (kernelVector hk hd) p σ τ) T := by
  have hb := h.curve_balance hN hT hτ e hk hd hF hp hC hc heq
  have hu := hv.unique (hp.reference hc) hT
  refine ⟨hb.integrable,fun s hs => ?_⟩
  unfold curve referencePairing
  rw [hu hs,hu (Set.left_mem_Icc.mpr hT.le)]
  exact hb.increment s hs

/-- The pairing against the product logarithm has an integrable rate
up to T even if the ordinary current is only known locally in time. -/
theorem Selected.log_balance (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T)
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (hc : 0 < c)
    (heq : ReferenceEquation A κ F (Function.curry p) e σ T) (hv : ReferenceVersion r v T c) :
    let W := kernelMatrix hk hd
    let U := kernelVector hk hd
    let D := particlePairing q (absoluteRate (densityScore q w) e f U τ)
    IntegralBalance (referencePairing q v)
      (fun a => D a - N * relativeRate q w e W U p σ τ a) T :=
  pairing_balance hN (h.production hN hT hτ e.orthonormal hk hd hF).2.1
    (h.balance hN hT hτ e hk hd hF hp hC hc heq hv)

end Skew

end

end JabinWang
