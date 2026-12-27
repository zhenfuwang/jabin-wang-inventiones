import JabinWang.InitialTrace

/-!
# Theorem 1 with a strong initial trace

A single selected law attains the assigned particle data in L¹ and
all the initial relative entropies. Both assertions also hold as
essential limits of the original laws.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ}

structure InitialComparison (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (r v : ℝ → Cell d → ℝ) (κ : KernelDistribution d) (f : Cell d → ℝ)
    (t σ σN c : ℝ) : Prop extends ClosedComparison ρ q r v κ f t σ σN c where
  selected_limit : Tendsto (fun s => particleEntropy (torusVolume d) (q s) (v s))
    (𝓝[Icc 0 t] 0) (𝓝 (particleEntropy (torusVolume d) (ρ 0) (r 0)))
  original_limit : Tendsto (fun s => particleEntropy (torusVolume d) (ρ s) (r s))
    (traceFilter t 0) (𝓝 (particleEntropy (torusVolume d) (ρ 0) (r 0)))
  kl_limit : Tendsto (fun s => particleKL (torusVolume d) (ρ s) (r s))
    (traceFilter t 0) (𝓝 (particleKL (torusVolume d) (ρ 0) (r 0)))

theorem ClosedComparison.with_initial (h : ClosedComparison ρ q r v κ f t σ σN c)
    (hN : 0 < N) (ht : 0 < t) (hq : ParticleVersion ρ q t) (hv : ReferenceVersion r v t c)
    {B : ℝ → ℝ} (htr : ClosedTraces ρ q (fun _ _ => 1) t B)
    (hc : ContinuousWithinAt (fun u => particleEntropy (torusVolume d) (q u) (v u)) (Icc 0 t) 0) :
    InitialComparison ρ q r v κ f t σ σN c := by
  have he (s) (ha : ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] q s)
      (hb : v s =ᵐ[volume] r s) :
      particleEntropy (torusVolume d) (q s) (v s) =
        particleEntropy (torusVolume d) (ρ s) (r s) := by
    rw [particleEntropy_congr_reference _ hb]
    refine congrArg (· / (N : ℝ)) (integral_congr_ae ?_)
    filter_upwards [ha] with x hx
    simp only [hx]
  have hk (s) (hs : s ∈ Icc 0 t) (ha : ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] q s)
      (hb : v s =ᵐ[volume] r s) :
      ENNReal.ofReal (particleEntropy (torusVolume d) (ρ s) (r s)) =
        particleKL (torusVolume d) (ρ s) (r s) := by
    obtain ⟨hi, hh⟩ := particleKL_formula hN (ae_of_all _ (htr.nonneg s))
      (htr.mass s hs) (ae_of_all _ (hv.pos hs)) (hv.density s hs).2
    rw [← he s ha hb, ← hh, ENNReal.ofReal_toReal
      (hi.mpr (htr.reference_endpoint hv.toTraceReference hs).integrable_log_ratio)]
    exact particleKL_congr ha.symm (ae_restrict_of_ae hb)
  have hl := hc.tendsto
  rw [he 0 hq.initial hv.initial] at hl
  have hag : ∀ᶠ s in traceFilter t 0, ρ s =ᵐ[Measure.pi (fun _ => torusVolume d)] q s ∧
      v s =ᵐ[volume] r s ∧ s ∈ Icc 0 t :=
    (hq.agree.and (hv.agree.and (ae_restrict_mem measurableSet_Icc))).filter_mono inf_le_right
  have hr : Tendsto (fun s => particleEntropy (torusVolume d) (ρ s) (r s))
      (traceFilter t 0) (𝓝 (particleEntropy (torusVolume d) (ρ 0) (r 0))) :=
    (hl.mono_left (traceFilter_le t 0)).congr' (hag.mono fun s hs => he s hs.1 hs.2.1)
  refine ⟨h, hl, hr, ?_⟩
  rw [← hk 0 (left_mem_Icc.mpr ht.le) hq.initial hv.initial]
  exact (ENNReal.tendsto_ofReal hr).congr' (hag.mono fun s hs => hk s hs.2.2 hs.1 hs.2.1)

theorem theorem1_initial (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ σN t) :
    ∃ q w, EndpointSolution ρ q w e F f κ σN t ∧ StrongTraceAt ρ q t 0 (ρ 0) ∧
      ∀ {r : ℝ → Cell d → ℝ} {P : Set ℝ} {σ c : ℝ}, 0 < σ → 0 < c →
        TorusReference r t c P → referenceExponent d ∈ P → CompactFluxEquation κ F r e σ t →
        (∃ v, ReferenceVersion r v t c ∧ TorusReference v t c P ∧ SpaceTimeFluxEquation κ F v e σ t) ∧
        ∀ v, ReferenceVersion r v t c → InitialComparison ρ q r v κ f t σ σN c := by
  obtain ⟨q, w, hq, hall⟩ := theorem1_common_traces hN ht hσN e hk hd hF h0 hsol
  obtain ⟨_, htr⟩ := hq.traces
  refine ⟨q, w, hq, hq.strong_initial hN ht hσN e hk hd hF h0, ?_⟩
  intro r P σ c hσ hc hr hp heq
  obtain ⟨hv, h⟩ := hall hσ hc hr hp heq
  exact ⟨hv, fun v hz => (h v hz).with_initial hN ht hq.version hz htr
    (hq.relative_continuous_initial hN ht hσN e hk hd hF h0 hc hr hp heq hz)⟩

end JabinWang
