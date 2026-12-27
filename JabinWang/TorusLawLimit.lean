import JabinWang.TransportLimit
import JabinWang.TransportTime

/-!
# Weak limits on the quotient torus

Continuous tests on the quotient pull back to bounded tests on the
ambient cells. This gives a common limiting filter for both marginals
in the transport estimate at any selected trace, including the last one.
-/

namespace JabinWang
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d N k : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {q : (Fin N → Cell d) → ℝ}
  {r v : ℝ → Cell d → ℝ} {t s c : ℝ} {l : Filter ℝ}

theorem integral_torusLaw (hm : Measurable q)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ q x)
    {φ : (Fin N → FlatTorus d) → ℝ} (hφ : Continuous φ) :
    (∫ y, φ y ∂torusLaw q) =
      ∫ x, q x * φ (torusProjection x) ∂Measure.pi fun _ => torusVolume d := by
  rw [torusLaw, integral_map continuous_torusProjection.measurable.aemeasurable
    hφ.aestronglyMeasurable, lawOfDensity,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

theorem bounded_torus_test {φ : (Fin N → FlatTorus d) → ℝ} (hφ : Continuous φ) :
    BoundedObservable (fun x => φ (torusProjection x)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨(hφ.comp continuous_torusProjection).measurable, C,
    fun x => by simpa using hC (torusProjection x) (mem_univ _)⟩

theorem EssentialCluster.torusLaw_limit (h : EssentialCluster ρ q t s)
    (hρ : ProbabilityData ρ t) (hm : Measurable q)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => torusVolume d), 0 ≤ q x) :
    ∃ l : Filter ℝ, l.NeBot ∧ l ≤ traceFilter t s ∧
      ContinuousIntegralLimit (fun u => torusLaw (ρ u)) l (torusLaw q) := by
  obtain ⟨l, hl, hle, hlim⟩ := h
  refine ⟨l, hl, hle, fun φ hφ => ?_⟩
  have ht := bounded_torus_test hφ
  rw [integral_torusLaw hm hp hφ]
  refine (hlim _ ht.measurable ht.bounded).congr' ?_
  filter_upwards [hρ.probability.filter_mono (hle.trans inf_le_right)] with u hu
  exact (integral_torusLaw hρ.measurable.of_uncurry_left hu.1 hφ).symm

theorem TraceReference.bounded_test_continuous (h : TraceReference v t c)
    {φ : (Fin k → Cell d) → ℝ} (hφ : BoundedObservable φ) :
    ContinuousOn (fun u => ∫ x, productDensity k (v u) x * φ x
      ∂Measure.pi fun _ => torusVolume d) (Icc 0 t) := by
  obtain ⟨C, hC⟩ := hφ.bounded
  let M := |C| + 1
  have hp : 0 < M := by unfold M; positivity
  have hb (x) : |φ x / M| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact (hC x).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  have ht := h.test_continuous (hφ.measurable.div_const M) hb
  apply (ht.mul (continuousOn_const (c := M))).congr
  intro u _
  simp only [← mul_div_assoc, integral_div, div_mul_cancel₀ _ hp.ne']

theorem ReferenceVersion.torusLaw_limit (h : ReferenceVersion r v t c)
    (k : ℕ) (hs : s ∈ Icc 0 t) (hl : l ≤ traceFilter t s) :
    ContinuousIntegralLimit (fun u => Measure.pi (fun _ : Fin k => torusReferenceLaw (r u))) l
      (Measure.pi (fun _ : Fin k => torusReferenceLaw (v s))) := by
  intro φ hφ
  have he (u) (hu : u ∈ Icc 0 t) :
      (∫ y, φ y ∂Measure.pi (fun _ : Fin k => torusReferenceLaw (v u))) =
        ∫ x, productDensity k (v u) x * φ (torusProjection x)
          ∂Measure.pi fun _ => torusVolume d := by
    rw [← torusLaw_product k (fun x => (h.pos hu x).le) (h.measurable hu) (h.density u hu).2]
    exact integral_torusLaw (measurable_productDensity k (h.measurable hu))
      (ae_of_all _ (productDensity_nonneg k fun x => (h.pos hu x).le)) hφ
  rw [he s hs]
  have ht := (h.bounded_test_continuous (bounded_torus_test hφ) s hs).tendsto
  refine (ht.mono_left (hl.trans (traceFilter_le t s))).congr' ?_
  apply Eventually.filter_mono (hl.trans inf_le_right)
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.agree] with u hu hv
  have hr : r u =ᵐ[torusVolume d] v u := ae_restrict_of_ae hv.symm
  rw [torusReferenceLaw_congr hr, he u hu]

end JabinWang
