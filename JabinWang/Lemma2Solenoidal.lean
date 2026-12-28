import JabinWang.Lemma2
import JabinWang.DivergenceFreeKernel
import JabinWang.KLUpper

/-!
# Lemma 2 for a solenoidal kernel and matched diffusivities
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

/-- For every Sobolev slice the empirical and mean divergence both
vanish, including in the case of a singular velocity. -/
theorem DivergenceFreeKernel.divergenceDifference_eq_zero (h : DivergenceFreeKernel κ)
    {p : Cell d → ℝ} {g : Fin d → Cell d → ℝ} (hp : TorusW11 p g)
    (μ : Measure (ℝ × (Fin N → Cell d))) : divergenceDifference μ κ p = 0 := by
  have hz (x : Cell d) : kernelConvolution (kernelDiv κ) () p x = 0 := by
    unfold kernelConvolution
    exact (show Filter.Tendsto (fun n => kernelDiv κ () (fun y =>
        smoothSeq volume p n (x-y))) Filter.atTop (nhds 0) from
      tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n =>
        (h _ ((hp.test n).reflect x)).symm)).limUnder_eq
  simp only [divergenceDifference,hz,integral_zero,sub_zero]
  rw [← kernelParticleDivergence,h.particle_divergence,zero_div]

theorem DivergenceFreeKernel.interactionDivergence_zero (h : DivergenceFreeKernel κ)
    (hr : W1Reference r T c B C) (ρ : ℝ → (Fin N → Cell d) → ℝ) :
    interactionDivergence ρ κ r =ᵐ[volume.restrict (Icc 0 T)] 0 := by
  filter_upwards [hr.spatial] with s hs
  exact h.divergenceDifference_eq_zero hs.gradient.choose_spec.1 (particleSlice ρ s)

/-- Equality of diffusivities eliminates the entire viscosity cost.
Finiteness is requested in terms of the initial relative entropy. -/
theorem lemma2_solenoidal (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (hF : BoundedDivergence F f e)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e τ T) :
    IntervalIntegrable (interactionVelocity ρ κ r) volume 0 T ∧
      ∃ w, GradientSlab ρ w e T ∧ RelativeFisherData ρ w e r T ∧
        ∀ᵐ s ∂volume.restrict (Icc 0 T),
          particleEntropy (torusVolume d) (ρ s) (r s) + τ * fisherIntegral ρ w e r s ≤
            particleEntropy (torusVolume d) (ρ 0) (r 0) -
            (∫ t in (0:ℝ)..s, interactionVelocity ρ κ r t) := by
  obtain ⟨p,hp,_⟩ := SingularFlow.full_reference hr hT e.orthonormal hF hk heq
  have hi := ((hp.reference hc).initial_kl hT.le hN hsol.choose_spec.toProbabilityData).1.mp h0
  obtain ⟨hv,_,hb,w,hg,hf,ha⟩ := lemma2 hN hT hτ e hk hd.div_mem hF hi hsol hc hr heq
  refine ⟨hv,w,hg,hf,?_⟩
  filter_upwards [ha τ _ hτ le_rfl hb,ae_restrict_mem measurableSet_Icc] with s hs ht
  have hz : (∫ t in (0:ℝ)..s, interactionDivergence ρ κ r t) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact integral_eq_zero_of_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
        (hd.interactionDivergence_zero hr ρ))
  simp only [hz,sub_zero,sub_self,abs_zero,mul_zero,add_zero] at hs
  exact le_sub_iff_add_le.mp hs
end JabinWang
