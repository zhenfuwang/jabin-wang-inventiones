import JabinWang.MomentTrace
import JabinWang.InteractionTime
import JabinWang.TorusLogTest

/-!
# Divergence of initial time averages of a finite current
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {N d : ℕ} {T s : ℝ}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {f : (Fin N → Cell d) → ℝ}

local notation "m" => Measure.pi (fun _ : Fin N => torusVolume d)

theorem average_atTop_of_trace {a : ℝ → ℝ} (ht : 0 < T)
    (hi : IntegrableOn a (Ioc 0 T)) (hl : Tendsto a (traceFilter T 0) atTop) :
    Tendsto (fun s => (∫ t in Ioc 0 s, a t) / s) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨U,hU,V,hV,he⟩ := mem_inf_iff.mp (hl.eventually (eventually_ge_atTop B))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [Ioc_mem_nhdsGT ht,Ioo_mem_nhdsGT hε] with t hT h
  have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hT.2)
  have hv : ∀ᵐ x ∂volume.restrict (Icc 0 T), x ∈ V := hV
  have hl' : ∀ᵐ x ∂volume.restrict (Ioc 0 t), B ≤ a x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv,ae_restrict_mem measurableSet_Ioc]
      with x hx hx'
    change x ∈ {y | B ≤ a y}
    rw [he]
    refine ⟨hb ?_,hx⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx'.1]
    exact hx'.2.trans_lt h.2
  have hk : Integrable a (volume.restrict (Ioc 0 t)) := hi.mono_set (Ioc_subset_Ioc_right hT.2)
  have hm := integral_mono_ae (integrable_const B) hk hl'
  rw [setIntegral_const,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal h.1.le,
    smul_eq_mul,mul_comm] at hm
  exact (le_div_iff₀ h.1).mpr hm

/-- Despite finite total variation on the full interval, the current
has no finite right derivative at zero in this nonnegative observation. -/
theorem JointLimit.moment_average (h : JointLimit ρ q T)
    {p : ℝ → (Fin N → Cell d) → ℝ} (hv : ParticleVersion p q T)
    (ht : 0 < T) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : ¬ Integrable f (lawOfDensity m (q 0)))
    (ha : Integrable (fun z => f z.2) (particleLaw m q T)) :
    Tendsto (fun s => (∫ z, f z.2 ∂particleLaw m p s) / s) (𝓝[>] 0) atTop := by
  have hj := (particleLaw_integral ht.le h.measurable h.nonneg ha).2
  have hx : ParticleVersion q q T := hv.symm.trans hv
  have hl := h.moment_limit hx ht (left_mem_Icc.mpr ht.le) hf hn hi ha
  refine (average_atTop_of_trace ht
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hj) hl).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT ht] with t htm
  have hb := ha.mono_measure (particleLaw_mono _ _ htm.2)
  rw [hv.law htm.2,(particleLaw_integral htm.1.le h.measurable h.nonneg hb).1,
    intervalIntegral.integral_of_le htm.1.le]

end JabinWang
