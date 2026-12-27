import JabinWang.EmpiricalTest
import JabinWang.TraceMarginal

/-!
# Closed time traces for the mean square error of empirical tests
-/

namespace JabinWang
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {N d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {p : (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {φ : Cell d → ℝ} {s T c : ℝ} {B : ℝ → ℝ}

theorem TraceReference.mean_continuous (h : TraceReference v T c)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    ContinuousOn (fun u => ∫ y, φ y ∂lawOfDensity (torusVolume d) (v u)) (Icc 0 T) := by
  refine (h.test_continuous (k := 1) (hφ.comp (measurable_pi_apply 0))
    (fun x => hb (x 0))).congr ?_
  intro u hu
  let ν := lawOfDensity (torusVolume d) (v u)
  haveI : IsProbabilityMeasure ν := lawOfDensity_probability
    (ae_of_all _ fun x => (h.pos hu x).le) (h.density u hu).2
  have he := measurePreserving_eval (fun _ : Fin 1 => ν) 0
  dsimp only
  rw [← integral_product_test (fun x => (h.pos hu x).le) (h.measurable hu) (h.density u hu).2]
  exact (congrArg (fun m => ∫ y, φ y ∂m) he.map_eq.symm).trans
    (integral_map he.measurable.aemeasurable hφ.aestronglyMeasurable)

/-- The two fixed tests are the empirical mean and its square. The
reference mean can vary along the trace filter. -/
theorem EssentialCluster.empirical_tendsto (h : EssentialCluster ρ p T s)
    (hs : s ∈ Icc 0 T) (hp : ProbabilityData ρ T) (hv : ReferenceVersion r v T c)
    (hn : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    ∃ l : Filter ℝ, l.NeBot ∧ l ≤ traceFilter T s ∧
      Tendsto (fun u => empiricalMSE (torusVolume d) (ρ u) (r u) φ) l
        (𝓝 (empiricalMSE (torusVolume d) p (v s) φ)) := by
  obtain ⟨l,hl,hle,hlim⟩ := h
  have ht : BoundedObservable φ := ⟨hφ,1,hb⟩
  have hf := ht.sampleMean (N := N)
  have h₁ := hlim _ hf.measurable hf.bounded
  have h₂ := hlim _ (hf.pow 2).measurable (hf.pow 2).bounded
  have ha := (hv.mean_continuous hφ hb s hs).tendsto.mono_left (hle.trans (traceFilter_le T s))
  refine ⟨l,hl,hle,?_⟩
  rw [empiricalMSE_expansion hn ht]
  refine ((h₂.sub ((ha.const_mul 2).mul h₁)).add (ha.pow 2)).congr' ?_
  apply Eventually.filter_mono (hle.trans inf_le_right)
  filter_upwards [hp.probability,hv.agree] with u hu he
  have hr : v u =ᵐ[torusVolume d] r u := ae_restrict_of_ae he
  exact (empiricalMSE_expansion hu.2 (r := v u) ht).symm.trans
    (empiricalMSE_congr (ae_eq_refl _) hr)

section Risk

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {φ r : X → ℝ} {p : (Fin N → X) → ℝ}

/-- The supremum is over deterministic tests after expectation.
The test may depend on time or the particle count. -/
noncomputable def empiricalRisk (μ : Measure X) (p : (Fin N → X) → ℝ) (r : X → ℝ) : ℝ≥0∞ :=
  ⨆ φ : {f : X → ℝ // Measurable f ∧ ∀ x, |f x| ≤ 1}, ENNReal.ofReal (empiricalMSE μ p r φ.val)

theorem empiricalMSE_le_risk (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal (empiricalMSE μ p r φ) ≤ empiricalRisk μ p r :=
  le_iSup (fun f : {f : X → ℝ // Measurable f ∧ ∀ x, |f x| ≤ 1} =>
    ENNReal.ofReal (empiricalMSE μ p r f.val)) ⟨φ,hφ,hb⟩

theorem empiricalRisk_le [IsProbabilityMeasure μ] (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hr : ∀ y, 0 < r y) (hMr : Measurable r) (hn : ∫ y, r y ∂μ = 1) :
    empiricalRisk μ p r ≤ 4 * (particleKL μ p r + ENNReal.ofReal (log √2 / N)) := by
  by_cases hfin : particleKL μ p r = ∞
  · simp [hfin]
  refine iSup_le fun f => (ENNReal.ofReal_le_ofReal
    (empiricalMSE_le hN hp hm hr hMr hn hfin f.property.1 f.property.2)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  exact ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_toReal hfin])

end Risk

noncomputable def intervalEmpiricalRisk (q : ℝ → (Fin N → Cell d) → ℝ) (v : ℝ → Cell d → ℝ)
    (T : ℝ) : ℝ≥0∞ := ⨆ s ∈ Icc 0 T, empiricalRisk (torusVolume d) (q s) (v s)

noncomputable def essentialEmpiricalRisk (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (T : ℝ) : ℝ≥0∞ := essSup (fun s => empiricalRisk (torusVolume d) (ρ s) (r s))
      (volume.restrict (Icc 0 T))

theorem ClosedTraces.intervalEmpiricalRisk_eq (h : ClosedTraces ρ q v T B)
    (hp : ProbabilityData ρ T) (hv : ReferenceVersion r v T c) :
    intervalEmpiricalRisk q v T = essentialEmpiricalRisk ρ r T := by
  apply le_antisymm
  · refine iSup₂_le fun s hs => iSup_le fun φ => ?_
    obtain ⟨l,hl,hle,ht⟩ := (h.essential hs).empirical_tendsto hs hp hv
      (h.mass s hs) φ.property.1 φ.property.2
    apply le_of_tendsto (ENNReal.tendsto_ofReal ht)
    apply Eventually.filter_mono (hle.trans inf_le_right)
    filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (Icc 0 T))
      (fun u => empiricalRisk (torusVolume d) (ρ u) (r u))] with u hu
    exact (empiricalMSE_le_risk φ.property.1 φ.property.2).trans hu
  · apply essSup_le_of_ae_le
    filter_upwards [ae_restrict_mem measurableSet_Icc,h.agree,hv.agree] with u hu he hr
    refine le_iSup₂_of_le u hu (iSup_le fun φ => ?_)
    have hr' : r u =ᵐ[torusVolume d] v u := ae_restrict_of_ae hr.symm
    rw [empiricalMSE_congr he.symm hr']
    exact empiricalMSE_le_risk φ.property.1 φ.property.2

end JabinWang
