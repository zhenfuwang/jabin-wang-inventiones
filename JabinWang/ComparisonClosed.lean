import JabinWang.ComparisonLinear
import JabinWang.ComparisonLaw
import JabinWang.Theorem1Initial

/-!
# All-time comparisons for first-order references
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open FirstOrder

variable {μ : Measure (State N d)}

open SingularFlow

variable {T : ℝ}

/-- A common comparison valid also for a stationary or inviscid reference.
The paper's estimate is recovered when the reference diffusion is positive. -/
structure Conclusions (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → State N d → E) (e : Fin d → E) (r v : ℝ → Cell d → ℝ)
    (κ : KernelDistribution d) (f : Cell d → ℝ) (T σ τ c : ℝ) : Prop
    extends Estimate ρ q w e r v κ f T σ τ c where
  logarithm : AbsolutelyContinuousOnInterval (referencePairing q v) 0 T
  quadratic : QuadraticEstimate ρ q r v κ T σ τ c
  shifted : ∀ θ, 0 < θ → θ ≤ τ →
    ClosedTraces ρ q v T (quadraticUpper ρ r κ T θ σ τ c)
  initial : 0 < σ → InitialComparison ρ q r v κ f T σ τ c

theorem Estimate.shifted (h : Estimate ρ q w e r v κ f T σ τ c) (hτ : 0 < τ)
    {D : ℝ → ℝ} (hq : ClosedTraces ρ q (fun _ _ => 1) T D)
    (hv : TraceReference v T c) (hc : ContinuousOn (referencePairing q v) (Icc 0 T))
    (θ : ℝ) (hθ : 0 < θ) (hle : θ ≤ τ) :
    ClosedTraces ρ q v T (quadraticUpper ρ r κ T θ σ τ c) := by
  refine hq.change_reference hv hc fun s hs => ?_
  have hb := (h.fisher hτ).bound θ hθ hle s hs
  have hd := div_nonneg (h.defect.nonneg s hs) (Nat.cast_nonneg (α := ℝ) N)
  have hβ := (div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 2)).trans
    (half_le_diffusionWeight σ hτ.le)
  have hi := mul_nonneg (sub_nonneg.mpr hβ) (fisherIntegral_nonneg ρ w e r s)
  exact le_trans (le_add_of_nonneg_right hd) ((le_add_of_nonneg_right hi).trans hb)

/-- The all-time conclusions depend on the estimates and the two
balance laws. No extra regularity of the drift is used here. -/
theorem Estimate.conclusions {A D L : ℝ → ℝ} (hu : Estimate ρ q w e r v κ f T σ τ c)
    (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (hρ : ProbabilityData ρ T) (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hversion : ParticleVersion ρ q T) (hq : ClosedTraces ρ q (fun _ _ => 1) T D)
    (hc : 0 < c) (hr : W1Reference r T c B C) (hv : ReferenceVersion r v T c)
    (ha₀ : DissipativeBalance (fun s => logPairing (Measure.pi fun _ => torusVolume d) (q s) (q s))
      (entropyDefect q w f κ τ) A T)
    (hb : IntegralBalance (referencePairing q v) L T) :
    Conclusions ρ q w e r v κ f T σ τ c := by
  have ha := hb.ac hT.le
  have hcont := ha.continuousOn
  rw [uIcc_of_le hT.le] at hcont
  have ht := hu.shifted hτ hq hv.toTraceReference hcont
  have hquad := quadraticEstimate_of_traces hN hT.le hv hρ (fun _ => ht τ hτ le_rfl)
  refine ⟨hu, ha, hquad, ht, fun hσ => ?_⟩
  have hpaper (hle : σ ≤ τ) : ClosedTraces ρ q v T (FirstOrder.upper ρ r κ f T σ τ c) := by
    refine hq.change_reference hv.toTraceReference hcont fun s hs => ?_
    exact (le_add_of_nonneg_right (div_nonneg (hu.defect.nonneg s hs) (Nat.cast_nonneg N))).trans
      (hu.linear hN hT.le hσ hle hv hρ hs)
  have hest : ReferenceEstimates ρ q r v κ f T σ τ c := by
    obtain ⟨hu', hm⟩ := hq.compare_suprema hN hρ hv
    refine ⟨hquad, fun hle => ?_, hu', hm⟩
    have hkl (s) (hs : s ∈ Icc 0 T) : particleKL (torusVolume d) (q s) (v s) ≤
        FirstOrder.extendedUpper ρ r κ f T σ τ c s := by
      rw [FirstOrder.extendedUpper_eq hN hT.le hσ hs.1 hv hρ h0]
      exact ((hpaper hle).estimate s hs).kl hN hv.toTraceReference hs
        (ae_of_all _ (hq.nonneg s)) (hq.mass s hs)
    exact ⟨uniformEstimate_of_bound hv hT hN hσ hc hρ (intrinsic hr) hkl, hkl⟩
  have hclosed : ClosedComparison ρ q r v κ f T σ τ c :=
    ⟨hest, ha, fun _ hs _ hcl => hcl.referencePairing_eq hs hv.toTraceReference
      hversion hq.nonneg hq.mass hcont, hpaper, ht⟩
  refine hclosed.with_initial hN hT hversion hv hq ?_
  have hrel : DissipativeBalance (fun s => N * particleEntropy (torusVolume d) (q s) (v s))
      (entropyDefect q w f κ τ) _ T :=
    ha₀.subtract hb (by
      intro s hs
      unfold particleEntropy
      rw [normalizedRelativeEntropy_split (hq.reference_endpoint hv.toTraceReference hs),
        mul_div_cancel₀ _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne']
      rfl)
  simpa only [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne'] using
    (hrel.continuous_initial hT.le).div_const (N : ℝ)

theorem conclusions (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ τ T)
    (hc : 0 < c) (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hv : ReferenceVersion r v T c) :
    Conclusions ρ q w e r v κ f T σ τ c := by
  have hu := estimate hN hT hτ e hk hd hF h0 h hc hr heq hv
  obtain ⟨p, hp, hpde⟩ := SingularFlow.select hr hT e.orthonormal hF hk heq
  have hg := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have hb := log_balance hN hT hτ e hk hd hF h0 h hp hg hc hpde hv
  obtain ⟨_,hq⟩ := h.traces
  exact hu.conclusions hN hT hτ
    (h.solution.toCompactEntropySolution.congr h.version.symm).toProbabilityData h0 h.version hq
    hc hr hv (h.absolute_balance hN hT hτ e hk hd hF h0) hb

end RoughReference

end JabinWang
