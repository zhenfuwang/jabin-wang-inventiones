import JabinWang.Lemma2Closed

/-!
# Lemma 2 with the two original signed terms and the stated constant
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

theorem interactionSigned_integral
    (hv : IntervalIntegrable (interactionVelocity ρ κ r) volume 0 T)
    (hd : IntervalIntegrable (interactionDivergence ρ κ r) volume 0 T)
    (hs : s ∈ Icc 0 T) :
    (∫ t in (0:ℝ)..s, interactionSigned ρ κ r t) =
      -(∫ t in (0:ℝ)..s, interactionVelocity ρ κ r t) -
       (∫ t in (0:ℝ)..s, interactionDivergence ρ κ r t) := by
  have hi := uIcc_subset_uIcc (left_mem_uIcc (a := (0:ℝ)) (b := T)) (Icc_subset_uIcc hs)
  unfold interactionSigned
  erw [intervalIntegral.integral_sub (hv.mono_set hi).neg (hd.mono_set hi)]
  simp only [Pi.neg_apply,intervalIntegral.integral_neg]

/-- Lemma 2 for the laws supplied to the two PDEs. Use β for the
positive lower bound on the particle diffusivity τ and σ for the
diffusivity of the reference equation. The displayed coefficient
takes any essential bound on the spatial log gradient, including its
full space-time Sobolev norm when available. -/
theorem lemma2 (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T) :
    IntervalIntegrable (interactionVelocity ρ κ r) volume 0 T ∧
    IntervalIntegrable (interactionDivergence ρ κ r) volume 0 T ∧
    LogScoreBound r T (Real.sqrt d * (FirstOrder.size r T / c)) ∧
    ∃ w, GradientSlab ρ w e T ∧ RelativeFisherData ρ w e r T ∧
      ∀ β M, 0 < β → β ≤ τ → LogScoreBound r T M →
      ∀ᵐ s ∂volume.restrict (Icc 0 T),
        particleEntropy (torusVolume d) (ρ s) (r s) ≤
          particleEntropy (torusVolume d) (ρ 0) (r 0) -
          (∫ t in (0:ℝ)..s, interactionVelocity ρ κ r t) -
          (∫ t in (0:ℝ)..s, interactionDivergence ρ κ r t) -
          β * fisherIntegral ρ w e r s +
          lemma2Coefficient N (initialBoltzmann ρ) κ f β M s * s * |σ-τ| := by
  obtain ⟨hi,hj,hb,q,w,hq,hg,hf,hdef,⟨v,hv⟩,ha⟩ :=
    lemma2_closed hN hT hτ e hk hd hF h0 hsol hc hr heq
  refine ⟨hi,hj,hb,w,hg,hf,fun β M hβ hl hM => ?_⟩
  have h := (ha v hv β M hβ hl hM).original hq.version hv hdef
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with s hs ht
  rw [interactionSigned_integral hi hj ht] at hs
  linarith only [hs]
end JabinWang
