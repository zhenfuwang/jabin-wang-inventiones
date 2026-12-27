import JabinWang.TorusLawLimit

/-!
# Exact recovery of the essential transport error

Every selected trace is an essential cluster of the raw laws. Passing
to a limiting coupling shows that the endpoint contributes no excess
transport error. Neither exchangeability nor uniqueness of the terminal
cluster is needed.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {r v : ℝ → Cell d → ℝ} {p t s c : ℝ} {B : ℝ → ℝ}

theorem EssentialCluster.transport_le {f : (Fin N → Cell d) → ℝ}
    (h : EssentialCluster ρ f t s) (hs : s ∈ Icc 0 t) (hp : 0 < p)
    (hq : ProbabilityData ρ t) (hv : ReferenceVersion r v t c) (hm : Measurable f)
    (hf : ∀ x, 0 ≤ f x) (hn : (∫ x, f x ∂Measure.pi fun _ => torusVolume d) = 1) (k : ℕ) :
    marginalTransport p k f (v s) ≤ essentialTransport p k ρ r t := by
  obtain ⟨l, hl, hle, hlim⟩ := h.torusLaw_limit hq hm (ae_of_all _ hf)
  have hμ : IsProbabilityMeasure (torusLaw f) := torusLaw_probability (ae_of_all _ hf) hn
  have hν : IsProbabilityMeasure (torusReferenceLaw (v s)) := by
    haveI := lawOfDensity_probability (ae_of_all _ fun x => (hv.pos hs x).le)
      (hv.density s hs).2
    exact Measure.isProbabilityMeasure_map continuous_torusPoint.measurable.aemeasurable
  apply iSup_le
  intro a
  have hc : Continuous (fun x : Fin N → FlatTorus d => x ∘ a) :=
    continuous_pi fun i => continuous_apply (a i)
  haveI := Measure.isProbabilityMeasure_map (μ := torusLaw f) hc.measurable.aemeasurable
  apply wasserstein_le_of_limit hp (hlim.map hc) (hv.torusLaw_limit k hs hle)
  · apply Eventually.filter_mono (hle.trans inf_le_right)
    filter_upwards [hq.probability] with u hu
    haveI := torusLaw_probability hu.1 hu.2
    exact Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  · apply Eventually.filter_mono (hle.trans inf_le_right)
    filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (Icc 0 t))
      (fun u => marginalTransport p k (ρ u) (r u))] with u hu
    exact (wasserstein_le_marginalTransport a).trans hu

theorem ClosedTraces.intervalTransport_eq (h : ClosedTraces ρ q v t B)
    (hq : ProbabilityData ρ t) (hv : ReferenceVersion r v t c) (hp : 0 < p) (k : ℕ) :
    intervalTransport p k q v t = essentialTransport p k ρ r t := by
  refine le_antisymm (iSup₂_le fun s hs => (h.essential hs).transport_le hs hp hq hv
    h.measurable.of_uncurry_left (h.nonneg s) (h.mass s hs) k) ?_
  have he : ParticleVersion ρ q t :=
    ⟨hq.measurable, h.measurable, h.initial.symm, h.agree.mono fun _ ha => ha.symm⟩
  exact essentialTransport_le_interval p k he hv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {σ σN : ℝ}

theorem SelectedLaw.transport_eq (h : SelectedLaw ρ q r v e F f κ t σ σN c)
    (hv : ReferenceVersion r v t c) (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞)
    (hp : 0 < p) (k : ℕ) :
    intervalTransport p k q v t = essentialTransport p k ρ r t := by
  obtain ⟨_, hρ, _⟩ := h.equation
  exact (h.traces h0).intervalTransport_eq hρ.toProbabilityData hv hp k

end JabinWang
