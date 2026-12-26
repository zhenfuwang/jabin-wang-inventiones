import JabinWang.DistributionalTrace
import JabinWang.EntropyUniform
import JabinWang.SetwiseDensity

/-!
# Recovering joint densities from distributional traces

At a fixed time take limits through nearby times outside null sets.
Uniform integrability supplied by entropy allows bounded measurable tests.
The setwise limit has a density. No intersection over an uncountable
family of exceptional sets is used.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped Topology

/-- Neighborhoods of a time, modulo null sets in the observation interval. -/
def traceFilter (t s : ℝ) : Filter ℝ := 𝓝 s ⊓ ae (volume.restrict (Icc 0 t))

variable {t s : ℝ}

theorem traceFilter_neBot (ht : 0 < t) (hs : s ∈ Icc 0 t) : (traceFilter t s).NeBot := by
  refine inf_neBot_iff.mpr ?_
  intro U hU V hV
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp hU
  have hs' : s ∈ closure (Ioo 0 t) := (closure_Ioo ht.ne).symm ▸ hs
  have hinter := mem_closure_iff.mp hs' W ho hw
  have hae : ∀ᵐ x ∂volume.restrict (Icc 0 t), x ∈ V := hV
  obtain ⟨x, hx, hwx, hxt⟩ := (Measure.dense_of_ae (ae_imp_of_ae_restrict hae)).exists_mem_open
    (ho.inter isOpen_Ioo) hinter
  exact ⟨x, hW hwx, hx (Ioo_subset_Icc_self hxt)⟩

theorem traceFilter_le (t s : ℝ) : traceFilter t s ≤ 𝓝[Icc 0 t] s :=
  inf_le_inf_left _ (le_principal_iff.mpr (ae_restrict_mem measurableSet_Icc))

/-- Essential limits at all points define a continuous function, including
at the two one-sided endpoints. -/
theorem continuousOn_of_traceFilter {f g : ℝ → ℝ} (ht : 0 < t)
    (h : ∀ s ∈ Icc 0 t, Tendsto f (traceFilter t s) (𝓝 (g s))) :
    ContinuousOn g (Icc 0 t) := by
  intro s hs
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hhalf := half_pos he
  obtain ⟨U, hU, V, hV, heq⟩ := mem_inf_iff.mp (Metric.tendsto_nhds.mp (h s hs) _ hhalf)
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp hU
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw), self_mem_nhdsWithin]
    with q hq hqt
  haveI := traceFilter_neBot ht hqt
  have hnear : ∀ᶠ u in traceFilter t q, dist (f u) (g s) < ε / 2 := by
    change {u | dist (f u) (g s) < ε / 2} ∈ traceFilter t q
    rw [heq]
    exact inter_mem (mem_inf_of_left (mem_of_superset (ho.mem_nhds hq) hW)) (mem_inf_of_right hV)
  obtain ⟨u, h₁, h₂⟩ := ((Metric.tendsto_nhds.mp (h q hqt) _ hhalf).and hnear).exists
  exact (dist_triangle_left _ _ (f u)).trans_lt (by linarith)

variable {d N : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ}

/-- Distributional time equations for fixed joint observables. The
primitive of the source may depend on the observable. -/
def JointWeakBalance (ρ : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ) : Prop :=
  ∀ φ, JointPeriodicTest φ → ∃ A, WeakTimeBalance
    (fun s => ∫ x, ρ s x * φ x ∂Measure.pi (fun _ => torusVolume d)) A t

theorem JointWeakBalance.limits (h : JointWeakBalance ρ t) (ht : 0 ≤ t)
    {φ : (Fin N → Cell d) → ℝ} (hφ : JointPeriodicTest φ) :
    ∃ f : ℝ → ℝ, f 0 = (∫ x, ρ 0 x * φ x ∂Measure.pi (fun _ => torusVolume d)) ∧
      f =ᵐ[volume.restrict (Icc 0 t)] (fun q => ∫ x, ρ q x * φ x ∂Measure.pi (fun _ => torusVolume d)) ∧
      ∀ s ∈ Icc 0 t, Tendsto (fun q => ∫ x, ρ q x * φ x ∂Measure.pi (fun _ => torusVolume d))
        (traceFilter t s) (𝓝 (f s)) := by
  obtain ⟨A, ha⟩ := h φ hφ
  obtain ⟨f, hf⟩ := ha.exists_trace ht
  refine ⟨f, hf.initial, hf.agree, fun s hs => ?_⟩
  exact ((hf.continuous s hs).mono_left (traceFilter_le t s)).congr'
    (hf.agree.filter_mono inf_le_right)

/-- A uniform bound at almost every time is enough. -/
def UniformParticleEntropy (ρ : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ) : Prop :=
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  ∃ B : ℝ, ∀ᵐ s ∂volume.restrict (Icc 0 t),
    Integrable (fun x => ρ s x * Real.log (ρ s x)) m ∧
      (∫ x, ρ s x * Real.log (ρ s x) ∂m) ≤ B

/-- The probability law at each time is the setwise essential limit.
All test limits at that time are realized by a single density. -/
theorem JointWeakBalance.density (h : JointWeakBalance ρ t) (ht : 0 < t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi (fun _ => torusVolume d)) = 1)
    (he : UniformParticleEntropy ρ t) (s : ℝ) (hs : s ∈ Icc 0 t) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    ∃ q : (Fin N → Cell d) → ℝ, Measurable q ∧ (∀ x, 0 ≤ q x) ∧ (∫ x, q x ∂m) = 1 ∧
      ∀ φ : (Fin N → Cell d) → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
        Tendsto (fun i => ∫ x, ρ i x * φ x ∂m) (traceFilter t s) (𝓝 (∫ x, q x * φ x ∂m)) := by
  intro m
  haveI := traceFilter_neBot ht hs
  have hμ : traceFilter t s ≤ ae (volume.restrict (Icc 0 t)) := inf_le_right
  have hmass' : ∀ᶠ u in traceFilter t s, (∫ x, ρ u x ∂m) = 1 :=
    ((ae_restrict_mem measurableSet_Icc).mono hmass).filter_mono hμ
  obtain ⟨B, hB⟩ := he
  have he' := hB.filter_mono hμ
  refine exists_setwise_density hp (fun i => hm.of_uncurry_left) hmass' ?_
    (entropy_uniform_ac hp hmass' he')
  intro φ hφ hb
  obtain ⟨ψ, hψ, hC, ha⟩ := exists_jointPeriodicTest_seq hφ hb
  refine exists_pairing_limit hp hmass' he' hφ hb (fun n => (hψ n).1.continuous.measurable)
    hC ha ?_
  intro n
  obtain ⟨f, _, _, hf⟩ := h.limits ht.le (hψ n)
  exact ⟨f s, hf s hs⟩

end JabinWang
