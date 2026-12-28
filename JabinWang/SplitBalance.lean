import JabinWang.EntropyFromLemma2

/-!
# Integrating the two interaction bounds in equation (41)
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

/-- Equation (41) with the unused half of the relative dissipation
and the entropy defect from (8). It holds at all selected times.
The integral on the right uses the given density functions. -/
structure SplitBalance (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (r v : ℝ → Cell d → ℝ) (κ : KernelDistribution d) (f : Cell d → ℝ)
    (σ τ β T M J : ℝ) : Prop where
  integrable : IntervalIntegrable (fun s => particleEntropy (torusVolume d) (ρ s) (r s))
    volume 0 T
  bound : ∀ s ∈ Icc 0 T,
    particleEntropy (torusVolume d) (q s) (v s) + entropyDefect q w f κ τ s / N +
      β / 2 * fisherIntegral ρ w e r s ≤
      particleEntropy (torusVolume d) (ρ 0) (r 0) +
        lemma2Coefficient N (initialBoltzmann ρ) κ f β M s * s * |σ-τ| +
        J * ∫ a in (0:ℝ)..s, (particleEntropy (torusVolume d) (ρ a) (r a) + 1 / N)

theorem Lemma2Bound.split_balance (h : Lemma2Bound ρ q w e r v κ f I σ τ β T M)
    (ht : 0 ≤ T) (hβ : 0 < β) (hq : ParticleVersion ρ q T) (hv : ReferenceVersion r v T c)
    (hr : Measurable (Function.uncurry r))
    (hd : EntropyDefect (entropyDefect q w f κ τ) T)
    (hi : IntervalIntegrable I volume 0 T) (hf : RelativeFisherData ρ w e r T)
    (hh : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      0 ≤ particleEntropy (torusVolume d) (ρ t) (r t) ∧
      |I t| ≤ β / 2 * fisherRate ρ w e r t +
        J * (particleEntropy (torusVolume d) (ρ t) (r t) + 1 / N)) :
    SplitBalance ρ q w e r v κ f σ τ β T M J := by
  have hp := h.interval ht hβ hq hv hr hd hi (hh.mono fun _ hx => hx.1)
  refine ⟨hp,fun s hs => ?_⟩
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hu : uIcc 0 s ⊆ uIcc 0 T := by
    rwa [uIcc_of_le hs.1,uIcc_of_le ht]
  have hF := (hf.integral.integrable.mono_set hu).const_mul (β/2)
  have hP := ((hp.mono_set hu).add
    (intervalIntegrable_const (c := 1 / (N:ℝ)))).const_mul J
  have hI := intervalIntegral.integral_mono_ae_restrict hs.1
    (hi.mono_set hu) (hF.add hP) ((ae_restrict_of_ae_restrict_of_subset hsub hh).mono
      fun _ hx => (le_abs_self _).trans hx.2)
  rw [intervalIntegral.integral_add hF hP,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,← hf.integral.increment s hs] at hI
  have h0 := mul_nonneg hβ.le (fisherIntegral_nonneg ρ w e r 0)
  linarith only [h s hs,hI,h0]
end JabinWang
