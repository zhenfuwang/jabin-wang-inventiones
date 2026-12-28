import JabinWang.SkewSelection
import JabinWang.ClosedRelativeBalance

/-!
# All-time dissipation and the absolute entropy balance for skew transport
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

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

/-- The same entropy ceiling controls all the selected values, including
the terminal cluster. The skew velocity makes no contribution to it. -/
theorem Selected.finiteAt (h : Selected A ρ q w e F f κ τ T) (hτ : 0 < τ)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    (hs : s ∈ Icc 0 T) : DissipationAt q w e f κ τ s := by
  have ht := h.prepared.testing
  have hf := h.prepared.fisher
  have hi := h.prepared.solution.finite hτ h.prepared.initial
  obtain ⟨_,htr⟩ := h.closed
  obtain ⟨hu,hv⟩ := ht.limitsAt he hk hs (hf.restrict hs.2)
  have hb := ht.continuousOn_ceiling (hs.1.trans hs.2) he hk hF hf τ
  have ha := (htr.essential hs).entropy hs hb ht.measurable.of_uncurry_left
    (ht.nonneg s) (ht.mass s hs)
  suffices hc : Integrable (fun x => q s x * Real.log (q s x)) (base N d) ∧
      KernelDissipation q w f κ τ s from
    ⟨hc.1,hf.restrict hs.2,hc.2,hu,hv⟩
  rw [kernelDissipation_iff_ceiling ht.measurable ht.nonneg]
  apply ha
  filter_upwards [ae_restrict_mem measurableSet_Icc,hi] with u hu hh
  exact ⟨ht.nonneg u,ht.mass u hu,hh.1,
    (kernelDissipation_iff_ceiling ht.measurable ht.nonneg).mp hh.2.2⟩

theorem Selected.dissipation (h : Selected A ρ q w e F f κ τ T) (hτ : 0 < τ)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    (hs : s ∈ Icc 0 T) : ExtendedDissipation q w f κ τ s := by
  have ht := h.prepared.testing
  have ha := h.finiteAt hτ he hk hF hs
  exact (extendedDissipation_iff hτ h.prepared.solution.toProbabilityData h.prepared.initial hs.2
    (ae_of_all _ (ht.nonneg s)) (ht.mass s hs) ha.fisher.measurable).mpr
    ⟨ha.entropy,ha.fisher,ha.dissipation⟩

theorem Selected.production (h : Selected A ρ q w e F f κ τ T)
    (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) :
    let g := absoluteRate (densityScore q w) e f (kernelVector hk hd) τ
    Integrable g (particleLaw (base N d) q T) ∧
    IntegralBalance (entropyCeiling q w f κ τ) (particlePairing q g) T ∧
    EntropyDefect (entropyDefect q w f κ τ) T := by
  intro g
  have ht := h.prepared.testing
  obtain ⟨hg,hz,hb⟩ := ht.ceiling_balance hT.le he (kernelSplit_chosen hk hd) hF
    h.prepared.fisher τ
  obtain ⟨_,htr⟩ := h.traces
  have hc := (hb.ac hT.le).continuousOn
  rw [Set.uIcc_of_le hT.le] at hc
  refine ⟨hg,hb,⟨sub_eq_zero.mpr hz,fun s hs => ?_,
    upperSemicontinuousOn_difference hc (htr.absolute_lsc hN)⟩⟩
  exact sub_nonneg.mpr ((kernelDissipation_iff_ceiling ht.measurable ht.nonneg).mp
    (h.finiteAt hτ he (kernelSplit_chosen hk hd) hF hs).dissipation)

theorem Selected.absolute_balance (h : Selected A ρ q w e F f κ τ T)
    (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (he : Orthonormal ℝ e) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) :
    DissipativeBalance (fun s => logPairing (base N d) (q s) (q s))
      (entropyDefect q w f κ τ)
      (particlePairing q (absoluteRate (densityScore q w) e f (kernelVector hk hd) τ)) T := by
  obtain ⟨_,hb,hδ⟩ := h.production hN hT hτ he hk hd hF
  refine ⟨hδ,hb.integrable,fun s hs => ?_⟩
  simpa only [entropyDefect,add_sub_cancel] using hb.increment s hs

end Skew

end

end JabinWang
