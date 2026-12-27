import JabinWang.MarginalTransport
import JabinWang.SelectedFamily

/-!
# Uniform transport errors in time

Use an essential supremum for the original measurable densities.
Every representative selected in Theorem 1 also gives a bound at every
time, including the two endpoints.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N k d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ} {p t c : ℝ}

noncomputable def essentialTransport (p : ℝ) (k : ℕ) (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (r : ℝ → Cell d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  essSup (fun s => marginalTransport p k (ρ s) (r s)) (volume.restrict (Icc 0 t))

noncomputable def intervalTransport (p : ℝ) (k : ℕ) (q : ℝ → (Fin N → Cell d) → ℝ)
    (v : ℝ → Cell d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ s ∈ Icc 0 t, marginalTransport p k (q s) (v s)

theorem essentialTransport_le (hp : 0 < p) (k : ℕ) (hq : ProbabilityData ρ t)
    (hv : ReferenceVersion r v t c) :
    essentialTransport p k ρ r t ≤ transportBound p (essentialMarginalError k ρ r t) := by
  apply essSup_le_of_ae_le
  filter_upwards [ae_restrict_mem measurableSet_Icc, hq.probability, hv.agree,
    ENNReal.ae_le_essSup (μ := volume.restrict (Icc 0 t))
      (fun s => marginalError (torusVolume d) k (ρ s) (r s))] with s hs hq' he hu
  have hr : r s =ᵐ[torusVolume d] v s := ae_restrict_of_ae he.symm
  change marginalTransport p k (ρ s) (r s) ≤ _
  rw [marginalTransport_congr p k (ae_eq_refl _) hr]
  exact (marginalTransport_le hp k hq'.1 hq'.2 hq.measurable.of_uncurry_left
    (fun x => (hv.pos hs x).le) (hv.measurable hs) (hv.density s hs).2).trans
      (transportBound_mono hp ((marginalError_congr k (ae_eq_refl _) hr).ge.trans hu))

theorem essentialTransport_le_interval (p : ℝ) (k : ℕ) (hq : ParticleVersion ρ q t)
    (hv : ReferenceVersion r v t c) :
    essentialTransport p k ρ r t ≤ intervalTransport p k q v t := by
  apply essSup_le_of_ae_le
  filter_upwards [ae_restrict_mem measurableSet_Icc, hq.agree, hv.agree] with s hs hq' hv'
  exact (marginalTransport_congr p k hq' (ae_restrict_of_ae hv'.symm)).le.trans
    (le_iSup₂_of_le s hs le_rfl)

theorem intervalTransport_le (hp : 0 < p) (k : ℕ) (hm : Measurable (Function.uncurry q))
    (hq : ∀ s x, 0 ≤ q s x)
    (hn : ∀ s ∈ Icc 0 t, (∫ x, q s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hv : TraceReference v t c) :
    intervalTransport p k q v t ≤ transportBound p (intervalMarginalError k q v t) := by
  refine iSup₂_le fun s hs => ?_
  exact (marginalTransport_le hp k (ae_of_all _ (hq s)) (hn s hs) hm.of_uncurry_left
    (fun x => (hv.pos hs x).le) (hv.measurable hs) (hv.density s hs).2).trans
    (transportBound_mono hp (le_iSup₂_of_le s hs le_rfl))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d} {σ σN : ℝ}

theorem SelectedLaw.intervalTransport_le (h : SelectedLaw ρ q r v e F f κ t σ σN c)
    (hv : ReferenceVersion r v t c) (hp : 0 < p) (k : ℕ) :
    intervalTransport p k q v t ≤ transportBound p (intervalMarginalError k q v t) := by
  obtain ⟨_, _, hc⟩ := h.equation
  exact JabinWang.intervalTransport_le hp k h.measurable' hc.nonneg hc.mass hv.toTraceReference

end JabinWang
