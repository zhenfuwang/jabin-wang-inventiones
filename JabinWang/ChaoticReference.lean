import JabinWang.MeanObservation
import JabinWang.TraceEstimate

/-!
# Changing the target of an entropically convergent particle sequence
-/

namespace JabinWang

open Filter MeasureTheory Real
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} {r s φ : X → ℝ} {p : (Fin N → X) → ℝ}

/-- Uniformly positive probability density with a bounded logarithm. -/
structure LogDensity (μ : Measure X) (r : X → ℝ) : Prop where
  pos : ∀ x, 0 < r x
  measurable : Measurable r
  mass : ∫ x, r x ∂μ = 1
  log_bound : ∃ B : ℝ, ∀ x, ‖Real.log (r x)‖ ≤ B

theorem TraceReference.logDensity {d : ℕ} {u : ℝ → Cell d → ℝ} {T c t : ℝ}
    (h : TraceReference u T c) (ht : t ∈ Set.Icc 0 T) : LogDensity (torusVolume d) (u t) := by
  obtain ⟨B,hb⟩ := h.logBound
  exact ⟨h.pos ht,h.measurable ht,(h.density t ht).2,B,hb t ht⟩

namespace LogDensity

variable (hr : LogDensity μ r) (hs : LogDensity μ s)

include hr hs

omit [IsProbabilityMeasure μ] in
theorem ratio : BoundedObservable (fun x => Real.log (r x / s x)) := by
  obtain ⟨A,ha⟩ := hr.log_bound
  obtain ⟨B,hb⟩ := hs.log_bound
  refine ⟨(hr.measurable.div hs.measurable).log,A + B,fun x => ?_⟩
  rw [Real.log_div (hr.pos x).ne' (hs.pos x).ne', ← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add (ha x) (hb x))

theorem finite : densityKL μ r s ≠ ∞ :=
  (densityKL_formula (ae_of_all _ fun x => (hr.pos x).le) (ae_of_all _ hs.pos)
    hr.mass hs.mass).1.mpr ((hr.ratio hs).weighted (integrable_of_integral_eq_one hr.mass))

theorem change_finite (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hf : particleKL μ p r ≠ ∞) : particleKL μ p s ≠ ∞ := by
  obtain ⟨_,ha⟩ := hr.log_bound
  obtain ⟨_,hb⟩ := hs.log_bound
  exact (particleKL_finite_iff hN hp hm hs.pos hs.mass hs.measurable hb).mpr
    ((particleKL_finite_iff hN hp hm hr.pos hr.mass hr.measurable ha).mp hf)

theorem change_eq (hN : 0 < N)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ p x)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hf : particleKL μ p r ≠ ∞) :
    (particleKL μ p s).toReal = (particleKL μ p r).toReal +
      particleMean μ p (fun x => Real.log (r x / s x)) := by
  obtain ⟨hi,he⟩ := particleKL_formula hN hp hm (ae_of_all _ hr.pos) hr.mass
  rw [(particleKL_formula hN hp hm (ae_of_all _ hs.pos) hs.mass).2,he]
  let g (x : X) := Real.log (r x / s x)
  have hl (x : Fin N → X) : tensorSum N g x =
      Real.log (productDensity N r x) - Real.log (productDensity N s x) := by
    rw [log_productDensity (fun i => hr.pos (x i)),log_productDensity (fun i => hs.pos (x i)),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Real.log_div (hr.pos _).ne' (hs.pos _).ne'
  have hx (x) : p x * Real.log (p x / productDensity N s x) =
      p x * Real.log (p x / productDensity N r x) + p x * tensorSum N g x := by
    by_cases hz : p x = 0
    · simp [hz]
    have hr' : 0 < productDensity N r x := Finset.prod_pos fun i _ => hr.pos (x i)
    have hs' : 0 < productDensity N s x := Finset.prod_pos fun i _ => hs.pos (x i)
    rw [hl,Real.log_div hz hr'.ne',Real.log_div hz hs'.ne']
    ring
  have ht : BoundedObservable g := hr.ratio hs
  unfold particleEntropy normalizedRelativeEntropy particleMean
  simp_rw [hx]
  rw [integral_add (hi.mp hf) ((ht.tensorSum N).weighted (integrable_of_integral_eq_one hm)),add_div]

/-- The reference may be changed after taking the limit. The conclusion
uses extended KL divergences and does not require symmetry of the laws. -/
theorem change_limit {P : ∀ N : ℕ, (Fin N → X) → ℝ}
    (hp : ∀ N, 0 < N → ∀ᵐ x ∂Measure.pi (fun _ => μ), 0 ≤ P N x)
    (hm : ∀ N, 0 < N → (∫ x, P N x ∂Measure.pi fun _ => μ) = 1)
    (hl : Tendsto (fun N => particleKL μ (P N) r) atTop (𝓝 0)) :
    Tendsto (fun N => particleKL μ (P N) s) atTop (𝓝 (densityKL μ r s)) := by
  have hg := particleMean_tendsto hp hm hr.pos hr.measurable hr.mass hl (hr.ratio hs)
  rw [← (densityKL_formula (ae_of_all _ fun x => (hr.pos x).le) (ae_of_all _ hs.pos)
    hr.mass hs.mass).2] at hg
  have ht : Tendsto (fun N => (particleKL μ (P N) r).toReal) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  have hh := ENNReal.tendsto_ofReal (ht.add hg)
  rw [zero_add,ENNReal.ofReal_toReal (hr.finite hs)] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0,hl.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with N hN hfin
  rw [← hr.change_eq hs hN (hp N hN) (hm N hN) hfin.ne]
  exact ENNReal.ofReal_toReal (hr.change_finite hs hN (hp N hN) (hm N hN) hfin.ne)

end LogDensity

end JabinWang
