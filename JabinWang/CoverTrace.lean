import JabinWang.MeanMarginal
import JabinWang.TraceMarginal

/-!
# Simultaneous tests for the time trace of the mean squared error
-/

namespace JabinWang
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] {N k d : ℕ}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {p : (Fin N → Cell d) → ℝ}
  {r v : ℝ → Cell d → ℝ} {s T c : ℝ} {B : ℝ → ℝ}

/-- At the target time a sign test attains the L¹ norm. At almost
every nearby time the same test gives a lower bound. All selections
use the same filter coming from the joint law. -/
theorem marginal_cluster_test {l : Filter ℝ} (hle : l ≤ traceFilter T s)
    (hl : ∀ φ : (Fin N → Cell d) → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      Tendsto (fun u => ∫ x, ρ u x * φ x ∂Measure.pi (fun _ => torusVolume d)) l
        (𝓝 (∫ x, p x * φ x ∂Measure.pi (fun _ => torusVolume d))))
    (hs : s ∈ Icc 0 T) (hp : ProbabilityData ρ T) (hv : ReferenceVersion r v T c)
    (hm : Measurable p) (hn : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1)
    (a : Fin k ↪ Fin N) :
    let μ := torusVolume d
    let m := Measure.pi (fun _ : Fin k => μ)
    ∃ g : ℝ → ℝ≥0∞, Tendsto g l (𝓝 (eLpNorm (marginalDensity μ a p - productDensity k (v s)) 1 m)) ∧
      ∀ᶠ u in l, g u ≤ eLpNorm (marginalDensity μ a (ρ u) - productDensity k (r u)) 1 m := by
  intro μ m
  have hi := integrable_of_integral_eq_one (marginalDensity_mass a hn)
  have hj := integrable_of_integral_eq_one (integral_productDensity k (hv.density s hs).2)
  obtain ⟨φ,hφ,hb,he⟩ := l1_sign_test (measurable_marginalDensity _ a hm)
    (measurable_productDensity k (hv.measurable hs)) hi hj
  have ht : BoundedObservable φ := ⟨hφ,1,hb⟩
  have h₁ := hl (fun x => φ (x ∘ a)) (ht.projection a).measurable (ht.projection a).bounded
  have h₂ := (hv.test_continuous hφ hb s hs).tendsto.mono_left (hle.trans (traceFilter_le T s))
  rw [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (hi.sub hj),
    he,marginalDensity_test a hn ht]
  refine ⟨_,ENNReal.tendsto_ofReal (h₁.sub h₂),?_⟩
  apply Eventually.filter_mono (hle.trans inf_le_right)
  filter_upwards [ae_restrict_mem measurableSet_Icc,hp.probability,hv.agree] with u hu hu' he'
  have ha : v u =ᵐ[μ] r u := ae_restrict_of_ae he'
  have hi' := integrable_of_integral_eq_one (marginalDensity_mass a hu'.2)
  have hj' := integrable_of_integral_eq_one (integral_productDensity k (hv.density u hu).2)
  have hh := l1_test_le hi' hj' hφ hb
  rw [marginalDensity_test a hu'.2 ht] at hh
  exact hh.trans_eq (eLpNorm_congr_ae ((ae_eq_refl _).sub (productDensity_congr k ha)))

end JabinWang
