import JabinWang.SkewLaw
import JabinWang.ComparisonClosed
import JabinWang.InitialTrace

/-!
# Entropy, information and strong traces for the skew system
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

theorem Selected.strong_of_continuous_defect (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T)
    (hs : s ∈ Icc 0 T) (hi : s = T → ParticleCurrent ρ F T)
    (hc : ContinuousWithinAt (entropyDefect q w f κ τ) (Icc 0 T) s) :
    StrongTraceAt ρ q T s (q s) := by
  obtain ⟨_,hq⟩ := h.traces
  have ha := h.absolute_balance hN hT hτ e.orthonormal hk hd hF
  exact hq.strong_of_entropy_continuous hT hs
    (fun he => (h.closed_of_current hT e (kernelSplit_chosen hk hd) hF.measurable (hi he)).1)
    (ha.continuous_of_continuous_defect hs hc)

theorem Selected.strong_initial (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T) :
    StrongTraceAt ρ q T 0 (ρ 0) := by
  have ha := h.absolute_balance hN hT hτ e.orthonormal hk hd hF
  exact (h.strong_of_continuous_defect hN hT hτ e hk hd hF (Set.left_mem_Icc.mpr hT.le)
    (fun he => (hT.ne he).elim) (ha.defect.continuous_initial hT.le)).congr h.version.initial.symm

theorem Selected.relative_balance (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T)
    (hp : SelectedDensity r p T c B C) (hC : 0 ≤ C) (hc : 0 < c)
    (heq : ReferenceEquation A κ F (Function.curry p) e σ T) (hv : ReferenceVersion r v T c) :
    let W := kernelMatrix hk hd
    let U := kernelVector hk hd
    DissipativeBalance (fun s => N * particleEntropy (torusVolume d) (q s) (v s))
      (entropyDefect q w f κ τ) (fun s => N * relativeRate q w e W U p σ τ s) T := by
  intro W U
  obtain ⟨_,hq⟩ := h.traces
  have hb := h.log_balance hN hT hτ e hk hd hF hp hC hc heq hv
  have ha := (h.absolute_balance hN hT hτ e.orthonormal hk hd hF).subtract hb
    (H' := fun s => N * particleEntropy (torusVolume d) (q s) (v s)) (by
      intro s hs
      dsimp only [particleEntropy]
      rw [normalizedRelativeEntropy_split (hq.reference_endpoint hv.toTraceReference hs),
        mul_div_cancel₀ _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne']
      rfl)
  simpa only [sub_sub_cancel] using ha

theorem Selected.conclusions (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h : Selected A ρ q w e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : ReferenceEquation A κ F r e σ T)
    (hv : ReferenceVersion r v T c) : Conclusions ρ q w e r v κ f T σ τ c := by
  have hu := h.estimate hN hT hτ e hk hd hF hc hr heq hv
  obtain ⟨p,hp,hpde⟩ := heq.select hr hT e.orthonormal hF hk
  have hg := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have hb := h.log_balance hN hT hτ e hk hd hF hp hg hc hpde hv
  obtain ⟨_,hq⟩ := h.traces
  exact hu.conclusions hN hT hτ (h.prepared.solution.congr h.version.symm).toProbabilityData
    (h.version.initial_absolute.trans_ne h.prepared.initial) h.version hq hc hr hv
    (h.absolute_balance hN hT hτ e.orthonormal hk hd hF) hb

end Skew

end

end JabinWang
