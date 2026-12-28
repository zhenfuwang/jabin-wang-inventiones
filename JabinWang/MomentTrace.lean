import JabinWang.DensityImage
import JabinWang.JointLimit
import JabinWang.LogMoment
import JabinWang.ParticleVersion

/-!
# Unbounded observations at a trace of the particle law
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {N d : ℕ} {T s : ℝ}
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {f : (Fin N → Cell d) → ℝ}

local notation "m" => Measure.pi (fun _ : Fin N => torusVolume d)

/-- A divergent nonnegative moment admits bounded Borel minorants with
arbitrarily large integrals. -/
theorem exists_bounded_minorant {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : ¬ Integrable g μ) (B : ℝ) :
    ∃ v, BoundedObservable v ∧ (∀ x, v x ≤ g x) ∧ B < ∫ x, v x ∂μ := by
  let v := fun (n : ℕ) x => min (g x) (n : ℝ)
  have hp (n x) : 0 ≤ v n x := le_min (hn x) (Nat.cast_nonneg _)
  have hv (n) : BoundedObservable (v n) := by
    refine ⟨hg.min measurable_const,n,fun x => ?_⟩
    rw [abs_of_nonneg (hp n x)]
    exact min_le_right _ _
  by_contra! hb
  apply hi
  refine (fatou_bound (fun n => (hv n).integrable μ)
    (fun n => ae_of_all _ (hp n)) hg ?_ (fun n => hb _ (hv n) (fun _ => min_le_left _ _))).1
  refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))] with n h
  exact (min_eq_left h).symm

/-- An infinite moment at a trace forces arbitrarily high moments
throughout a neighborhood, wherever the real integrals exist. -/
theorem JointLimit.eventually_moment (h : JointLimit ρ q T) (ht : 0 < T) (hs : s ∈ Icc 0 T)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : ¬ Integrable f (lawOfDensity m (q s))) (B : ℝ) :
    ∀ᶠ t in 𝓝[Icc 0 T] s, Integrable (fun x => q t x * f x) m →
      B < ∫ x, q t x * f x ∂m := by
  have hp (t) := ae_of_all m (h.nonneg t)
  haveI := lawOfDensity_probability (hp s) (h.mass s hs)
  obtain ⟨v,hv,hle,hb⟩ := exists_bounded_minorant hf hn hi B
  rw [density_integral h.measurable.of_uncurry_left (hp s)] at hb
  have hc := h.continuous ht hv.measurable hv.bounded s hs
  filter_upwards [hc.eventually (lt_mem_nhds hb),self_mem_nhdsWithin] with t hbt htm hi'
  refine lt_of_lt_of_le hbt (integral_mono
    (hv.weighted (integrable_of_integral_eq_one (h.mass t htm))) hi' ?_)
  exact fun x => mul_le_mul_of_nonneg_left (hle x) (h.nonneg _ _)

/-- A finite space-time current need not have a finite trace. In that
case its slice integrals tend essentially to infinity. -/
theorem JointLimit.moment_limit (h : JointLimit ρ q T)
    {p : ℝ → (Fin N → Cell d) → ℝ} (hv : ParticleVersion p q T)
    (ht : 0 < T) (hs : s ∈ Icc 0 T) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : ¬ Integrable f (lawOfDensity m (q s)))
    (ha : Integrable (fun z => f z.2) (particleLaw m q T)) :
    Tendsto (fun t => ∫ x, p t x * f x ∂m) (traceFilter T s) atTop := by
  have hw := (density_integrable (μ := (volume.restrict (Ioc 0 T)).prod m)
    h.measurable (ae_of_all _ fun z => h.nonneg z.1 z.2) _).mp ha
  have hx : ∀ᵐ t ∂volume.restrict (Icc 0 T), Integrable (fun x => q t x * f x) m := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hw.prod_right_ae
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [(h.eventually_moment ht hs hf hn hi B).filter_mono (traceFilter_le T s),
    (hv.agree.and hx).filter_mono (show traceFilter T s ≤ ae _ from inf_le_right)] with t hb he
  exact (hb he.2).le.trans_eq (integral_congr_ae (he.1.symm.mul (ae_eq_refl f)))

end JabinWang
