import JabinWang.ComparisonTraces

/-!
# Common closed-interval traces in Theorem 1

The choice of the particle solution precedes all reference data.
The material equation makes every logarithmic comparison continuous up
to the last time. In particular all the relative entropies are lower
semicontinuous for this same choice.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure ClosedComparison (ρ q : ℝ → (Fin N → Cell d) → ℝ)
    (r v : ℝ → Cell d → ℝ) (κ : KernelDistribution d) (f : Cell d → ℝ)
    (t σ σN c : ℝ) : Prop extends ReferenceEstimates ρ q r v κ f t σ σN c where
  logarithm : AbsolutelyContinuousOnInterval (referencePairing q v) 0 t
  cluster : ∀ s ∈ Icc 0 t, ∀ p, EssentialCluster ρ p t s →
    logPairing (Measure.pi fun _ => torusVolume d) p (productDensity N (v s)) =
      referencePairing q v s
  paper : σ ≤ σN → ClosedTraces ρ q v t (FirstOrder.upper ρ r κ f t σ σN c)
  shifted : ∀ θ, 0 < θ → θ ≤ σN →
    ClosedTraces ρ q v t (FirstOrder.quadraticUpper ρ r κ t θ σ σN c)

variable {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ} {P : Set ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}

theorem ClosedComparison.selected (h : ClosedComparison ρ q r v κ f t σ σN c)
    (hσN : 0 < σN) (hq : EndpointSolution ρ q w e F f κ σN t) :
    SelectedLaw ρ q r v e F f κ t σ σN c :=
  ⟨hq.version, ⟨w, hq.solution.toCompactEntropySolution.congr hq.version.symm, hq.solution⟩,
    h.quadratic, h.original, fun _ => h.shifted σN hσN le_rfl⟩

theorem ClosedComparison.lsc (h : ClosedComparison ρ q r v κ f t σ σN c) (hσN : 0 < σN) :
    LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (v s)) (Icc 0 t) :=
  (h.shifted σN hσN le_rfl).lsc

theorem EndpointSolution.comparison (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (hσ : 0 < σ) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (h : EndpointSolution ρ q w e F f κ σN t)
    (hr : TorusReference r t c P) (hp : referenceExponent d ∈ P)
    (heq : CompactFluxEquation κ F r e σ t) (hv : ReferenceVersion r v t c) :
    ClosedComparison ρ q r v κ f t σ σN c := by
  obtain ⟨B, hb⟩ := h.traces
  have hs := h.solution.toCompactEntropySolution.congr h.version.symm
  have hest := hb.reference_estimates hN ht hσN hσ hc e hk hd hF ⟨w, hs⟩ hr hp heq hv
  have ha := h.log_ac ht hσN hc e hk hd hF h0 hr hp heq hv
  have hcont := ha.continuousOn
  rw [uIcc_of_le ht.le] at hcont
  exact ⟨hest, ha, fun _ hu _ hcl => hcl.referencePairing_eq hu hv.toTraceReference
    h.version hb.nonneg hb.mass hcont,
    hest.original_traces hN ht.le hs.toProbabilityData h0 hv hb hcont hσ,
    fun _ => hest.quadratic_traces hN ht.le hs.toProbabilityData h0 hv hb hcont⟩

/-- One representative for (6), (8), both entropy bounds, the closed
interval suprema and lower semicontinuity for every reference solution.
The reference diffusivity may be chosen after the particle solution. -/
theorem theorem1_common_traces (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞)
    (hsol : EntropySolution ρ e F f κ σN t) :
    ∃ q w, EndpointSolution ρ q w e F f κ σN t ∧
      ∀ {r : ℝ → Cell d → ℝ} {P : Set ℝ} {σ c : ℝ}, 0 < σ → 0 < c →
        TorusReference r t c P → referenceExponent d ∈ P → CompactFluxEquation κ F r e σ t →
        (∃ v, ReferenceVersion r v t c ∧ TorusReference v t c P ∧ SpaceTimeFluxEquation κ F v e σ t) ∧
        ∀ v, ReferenceVersion r v t c → ClosedComparison ρ q r v κ f t σ σN c := by
  obtain ⟨q, w, hq, hall⟩ := theorem1_endpoints hN ht hσN e hk hd hF h0 hsol
  refine ⟨q, w, hq, ?_⟩
  intro r P σ c hσ hc hr hp heq
  exact ⟨(hall hσ hc hr hp heq).1,
    fun _ => hq.comparison hN ht hσN hσ hc e hk hd hF h0 hr hp heq⟩

end JabinWang
