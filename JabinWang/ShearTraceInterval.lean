import JabinWang.ShearModeLower
import JabinWang.SingularTrace
import JabinWang.InteriorSourceBounds

/-!
# A common time interval for all transverse probes
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

open FlowEnergy Inviscid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {u : ℝ × Cell d → ℝ}
  {P : Fin d → Cell d → ℝ} {F : Cell d → E}

/-- The short interval is chosen before the integrability exponent or
the test function. The trace at zero need only be specified on the cell. -/
theorem initial_interval (hu : SelectedDensity r u T c B C) (hT : 0 < T)
    (ha : 0 < a) (h0 : r 0 =ᵐ[torusVolume d] datum i a) :
    ∃ t ∈ Ioc 0 T, ∀ s ∈ Icc 0 t, ∀ᵐ x ∂torusVolume d, |u (s,x) - datum i a x| ≤ a/4 := by
  have hk : IsCompact (Icc 0 T ×ˢ Metric.closedBall (0 : Cell d) 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc := hk.uniformContinuousOn_of_continuous hu.continuous.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc (a/4) (by positivity)
  refine ⟨min T (δ/2), ⟨lt_min hT (by positivity),min_le_left _ _⟩, fun s hs => ?_⟩
  have hsT : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  have hsδ : s < δ := (hs.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  filter_upwards [ae_cell_norm_le d, ae_restrict_of_ae hu.initial, h0] with x hx he h0x
  have hm : x ∈ Metric.closedBall (0 : Cell d) 1 := by simpa using hx
  have hds : dist (s,x) ((0 : ℝ),x) < δ := by
    simp only [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1,
      max_eq_left hs.1]
    exact hsδ
  have H := (hd (s,x) ⟨hsT,hm⟩ (0,x) ⟨left_mem_Icc.mpr hT.le,hm⟩ hds).le
  rw [Real.dist_eq] at H
  exact (he.trans h0x) ▸ H

theorem holder_bounded (hpq : p.HolderConjugate q) (hv : AEStronglyMeasurable v (torusVolume d))
    (hM : 0 ≤ M) (hb : ∀ᵐ x ∂torusVolume d, |v x| ≤ M)
    (hz : PeriodicTest z) (i : Fin d) :
    |∫ x, v x * (sine i x * z x) ∂torusVolume d| ≤ M * moment q z := by
  refine holder hpq ((memLp_top_of_bound hv _ hb).mono_exponent le_top) ?_ hz i
  exact ENNReal.toReal_le_of_le_ofReal hM (by
    simpa using eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) (f := v) hb)

theorem short_rate {y w : ℝ → ℝ} (h : InteriorBalance y w T)
    (hy : IntervalIntegrable y volume 0 T) (hw : IntervalIntegrable w volume 0 T)
    (ht : t ∈ Ioc 0 T) (hb : ∀ s ∈ Icc 0 t, y s - y 0 ≤ B)
    (hl : ∀ᵐ s ∂volume.restrict (Icc 0 t), L ≤ w s) : t * L ≤ B := by
  have hi : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1.le, uIcc_of_le (ht.1.le.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  have hw' := hw.mono_set hi
  have hc := intervalIntegral.continuousOn_primitive_interval' hw' left_mem_uIcc
  rw [uIcc_of_le ht.1.le] at hc
  have hup : (∫ s in (0 : ℝ)..t, w s) ≤ B := by
    refine le_of_ae_le_Icc ht.1 hc.lowerSemicontinuousOn continuousOn_const ?_ t
      (right_mem_Icc.mpr ht.1.le)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2)
      (h.ae_primitive hy hw),ae_restrict_mem measurableSet_Icc] with s hs hst
    rw [← hs]
    exact hb s hst
  have hl' : (fun _ => L) ≤ᶠ[ae (volume.restrict (Icc 0 t))] w := hl
  simpa using (intervalIntegral.integral_mono_ae_restrict ht.1.le intervalIntegrable_const
    hw' hl').trans hup

end ShearRegularity

end JabinWang
