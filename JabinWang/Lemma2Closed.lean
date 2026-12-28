import JabinWang.SignedIntegrability
import JabinWang.Lemma2Transposed

/-!
# Lemma 2 with separate time-integrable actions on the original laws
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

theorem Lemma2Bound.congr {J : ℝ → ℝ} (h : Lemma2Bound ρ q w e r v κ f I σ τ β T M)
    (he : J =ᵐ[volume.restrict (Icc 0 T)] I) : Lemma2Bound ρ q w e r v κ f J σ τ β T M := by
  intro s hs
  have hi : (∫ z in (0:ℝ)..s, J z) = ∫ z in (0:ℝ)..s, I z := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1,restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) he
  rw [hi]
  exact h s hs

/-- Simultaneous choice of the endpoint laws and the weak density
gradient. Both distribution actions in (29) are integrable separately
on the entire interval, including when the external current is only
locally integrable in time. -/
theorem lemma2_closed (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T) :
    IntervalIntegrable (interactionVelocity ρ κ r) volume 0 T ∧
    IntervalIntegrable (interactionDivergence ρ κ r) volume 0 T ∧
    LogScoreBound r T (Real.sqrt d * (FirstOrder.size r T / c)) ∧
    ∃ q w, EndpointSolution ρ q w e F f κ τ T ∧ GradientSlab ρ w e T ∧
      RelativeFisherData ρ w e r T ∧ EntropyDefect (entropyDefect q w f κ τ) T ∧
      (∃ v, ReferenceVersion r v T c) ∧ ∀ v, ReferenceVersion r v T c →
        ∀ β M, 0 < β → β ≤ τ → LogScoreBound r T M →
          Lemma2Bound ρ q w e r v κ f (interactionSigned ρ κ r) σ τ β T M := by
  obtain ⟨q,w,p,hq,hp,hv,hdef,hb,hi,ha⟩ :=
    lemma2_transposed hN hT hτ e hk hd hF h0 hsol hc hr heq
  have hs := kernelSplit_chosen hk hd
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have ht := (hq.solution.interior hT hτ e hk hd hF.measurable
    (hq.version.initial_absolute.symm.trans_ne h0)).testing
  have hu := RoughReference.terminal hN hT hτ e hk hd hF h0 hq
  have hdv := (hu.divergence_rate e ht.nonneg hs hp hc hC).integrable T
    (right_mem_Icc.mpr hT.le)
  have hm := (hq.version.interaction_signed hp hC κ).trans
    (ht.signedRate_eq e.orthonormal hs hp hc hC)
  have he := ht.divergenceRate_eq hq.version e.orthonormal hs hp hc hC
  have hf := (hq.solution.finiteAt (hq.version.initial_absolute.symm.trans_ne h0) T
    (right_mem_Icc.mpr hT.le)).fisher
  have hgrad : GradientSlab ρ w e T := by
    refine ⟨hsol.choose_spec.toProbabilityData,
      hf.congr_density (hq.version.on_prefix le_rfl).symm, ?_⟩
    filter_upwards [ht.gradient, hq.version.agree] with s hs hx
    exact hs.congr_density hx.symm
  have hfisher := hu.fisher hq.version hT.le ht.nonneg hp hC hc hr.measurable e.orthonormal
  refine ⟨?_,?_,hb,q,w,hq,hgrad,hfisher,hdef,⟨_,hv⟩,fun v hz β M hβ hl hM =>
    (ha v hz β M hβ hl hM).congr hm⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le] at hi hdv ⊢
    have hI := hi.integrable.congr hm.symm
    have hD := hdv.integrable.congr he.symm
    exact (hI.neg.sub hD).congr (ae_of_all _ fun s => by
      simp only [Pi.sub_apply,Pi.neg_apply,interactionSigned]
      ring)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le] at hdv ⊢
  exact hdv.integrable.congr he.symm
end JabinWang
