import JabinWang.MarginalTest
import JabinWang.TraceSymmetry

/-!
# The time supremum of marginal errors

No exchangeability is required for the equality of suprema. A fixed
test at the selected slice suffices for the lower semicontinuity
argument. This includes the terminal time taken along a cluster filter.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {N k d : ℕ} {ρ q : ℝ → (Fin N → Cell d) → ℝ}
  {p : (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ} {B : ℝ → ℝ} {t s c : ℝ}

noncomputable def intervalMarginalError (k : ℕ) (q : ℝ → (Fin N → Cell d) → ℝ)
    (v : ℝ → Cell d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ s ∈ Icc 0 t, marginalError (torusVolume d) k (q s) (v s)

theorem EssentialCluster.marginal_test (h : EssentialCluster ρ p t s)
    (hs : s ∈ Icc 0 t) (hp : ProbabilityData ρ t) (hv : ReferenceVersion r v t c)
    (a : Fin k ↪ Fin N) {φ : (Fin k → Cell d) → ℝ} (hm : Measurable φ)
    (hb : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal ((∫ x, p x * φ (x ∘ a) ∂Measure.pi fun _ => torusVolume d) -
      ∫ y, productDensity k (v s) y * φ y ∂Measure.pi fun _ => torusVolume d) ≤
        essentialMarginalError k ρ r t := by
  obtain ⟨l, hl, hle, hlim⟩ := h
  have h₁ := hlim (fun x => φ (x ∘ a))
    (hm.comp (measurePreserving_projection (torusVolume d) a).measurable)
    ⟨1, fun x => hb (x ∘ a)⟩
  have h₂ := (hv.test_continuous hm hb s hs).tendsto.mono_left (hle.trans (traceFilter_le t s))
  refine le_of_tendsto (ENNReal.tendsto_ofReal (h₁.sub h₂)) ?_
  apply Eventually.filter_mono (hle.trans inf_le_right)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hp.probability, hv.agree,
    ENNReal.ae_le_essSup (μ := volume.restrict (Icc 0 t))
      (fun u => marginalError (torusVolume d) k (ρ u) (r u))] with u hu hprob he hu'
  have hr : v u =ᵐ[torusVolume d] r u := ae_restrict_of_ae he
  exact (marginal_test_le a hprob.2 (hv.density u hu).2 hm hb).trans
    ((marginalError_congr k (ae_eq_refl _) hr).le.trans hu')

theorem EssentialCluster.marginal_le (h : EssentialCluster ρ p t s)
    (hs : s ∈ Icc 0 t) (hp : ProbabilityData ρ t) (hv : ReferenceVersion r v t c)
    (hm : Measurable p) (hn : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1) (k : ℕ) :
    marginalError (torusVolume d) k p (v s) ≤ essentialMarginalError k ρ r t := by
  apply iSup_le
  intro a
  have hi := integrable_of_integral_eq_one (marginalDensity_mass a hn)
  have hj := integrable_of_integral_eq_one (integral_productDensity k (hv.density s hs).2)
  obtain ⟨φ, hφ, hb, he⟩ := l1_sign_test (measurable_marginalDensity _ a hm)
    (measurable_productDensity k (hv.measurable hs)) hi hj
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hi.sub hj),
    he, marginalDensity_test a hn (show BoundedObservable φ from ⟨hφ, 1, hb⟩)]
  exact h.marginal_test hs hp hv a hφ hb

theorem ClosedTraces.intervalMarginalError_eq (h : ClosedTraces ρ q v t B)
    (hp : ProbabilityData ρ t) (hv : ReferenceVersion r v t c) (k : ℕ) :
    intervalMarginalError k q v t = essentialMarginalError k ρ r t := by
  refine le_antisymm (iSup₂_le fun s hs => (h.essential hs).marginal_le hs hp hv
    h.measurable.of_uncurry_left (h.mass s hs) k) ?_
  apply essSup_le_of_ae_le
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.agree, hv.agree] with s hs he he'
  have hr : v s =ᵐ[torusVolume d] r s := ae_restrict_of_ae he'
  exact (marginalError_congr k he hr).ge.trans (le_iSup₂_of_le s hs le_rfl)

end JabinWang
