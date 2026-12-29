import JabinWang.JFA.FluxGrowth

/-!
# Velocity integration by parts on space-time

A weak velocity derivative on almost every time slice gives the full
velocity test rule. The Fisher integral controls each component and
justifies Fubini for these tests.
-/

namespace JabinWang.JFA
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {ι Y V : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Coordinates ι Y V}
  {p : ℝ → Y → ℝ} {U : ℝ → Y → ι → V} {τ T : ℝ}

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem component_cost (hτ : 0 < τ) (u : Y → ι → V) (y : Y) (i : ι) (a : V) :
    ‖⟪u y i,a⟫‖ ≤ (1 + dissipation τ u y / τ) * ‖a‖ := by
  have hb : τ * ‖u y i‖^2 ≤ dissipation τ u y :=
    Finset.single_le_sum (f := fun j => τ * ‖u y j‖^2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hu : ‖u y i‖^2 ≤ dissipation τ u y / τ := by rwa [le_div_iff₀ hτ,mul_comm]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  nlinarith [sq_nonneg (‖u y i‖-1)]

variable [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
  {m : Measure Y} [SigmaFinite m]

omit [FiniteDimensional ℝ Y] [SigmaFinite m] in
theorem Density.velocity_pairing {q c ψ : Y → ℝ} (hq : Density m q)
    (hi : Integrable c (lawOfDensity m q)) {v : Y}
    (hw : WeakPartial m q (fun y => q y * c y) v)
    (hd : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    (∫ y, fderiv ℝ ψ y v + c y * ψ y ∂lawOfDensity m q) = 0 := by
  have hc := (hd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hj : Integrable (fun y => q y * fderiv ℝ ψ y v) m :=
    hq.integrable.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hc
      (hs.fderiv_apply ℝ _)
  have hk : Integrable (fun y => q y * c y * ψ y) m :=
    ((hq.weighted _).mp hi).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hd.continuous hs
  rw [hq.integral]
  simp_rw [mul_add,← mul_assoc]
  rw [integral_add hj hk,hw ψ hd hs,neg_add_cancel]

omit [FiniteDimensional ℝ Y] [SigmaFinite m] [NormedSpace ℝ Y] in
theorem constant_growth (ν : Measure (ℝ × Y)) [IsFiniteMeasure ν] (a : ℝ × Y) :
    Integrable (fun w => ‖a‖ / (1+‖w‖)) ν := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) ‖a‖ (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

namespace FluxScore

variable (h : FluxScore X m p U τ T) (hp : DensityPath m p T) (hτ : 0 < τ)
  (hf : PathIntegrable (laws m p) (fisher τ U) T)

include h hp hτ hf

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem component_flow {t : ℝ} (ht : t ∈ Icc 0 T) (i : ι) (a : V) :
    Integrable (fun w => ⟪U w.1 w.2 i,a⟫) (flow m p t) := by
  haveI := (hp.restrict ht.2).finite
  have hi := h.fisher_flow hp hτ.le ht hf
  have hm : Measurable (fun w : ℝ × Y => ⟪U w.1 w.2 i,a⟫) :=
    (show Continuous (fun x => ⟪x,a⟫) by fun_prop).measurable.comp (h.measurable i)
  exact (((integrable_const (1:ℝ)).add (hi.div_const τ)).mul_const ‖a‖).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun w => component_cost hτ (U w.1) w.2 i a)

omit [FiniteDimensional ℝ V] in
theorem rule (i : ι) (a : V) :
    WeakRule m p T (fun _ => (0,X.kick i a)) (fun w => ⟪U w.1 w.2 i,a⟫) 0 := by
  haveI := hp.finite
  refine ⟨constant_growth _ _,?_⟩
  intro ψ hd hs _ t ht
  haveI := (hp.restrict ht.2).finite
  have hi := h.component_flow hp hτ hf ht i a
  have hj : Integrable (fun w => ⟪U w.1 w.2 i,a⟫ * ψ w) (flow m p t) :=
    hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hd.continuous hs
  have hu : Integrable (scoreOp X U i a ψ) (flow m p t) :=
    (compact_direction measurable_const (constant_growth _ _) hd hs).add hj
  refine ⟨hu,?_⟩
  unfold scoreOp at hu
  rw [zero_mul,(hp.restrict ht.2).integral hu ht.1,accumulated,
    intervalIntegral.integral_of_le ht.1,restrict_Ioc_eq_restrict_Icc]
  symm
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,restrict_time (h.derivative hτ) ht,
    ((hp.restrict ht.2).path hi ht.1).space] with s hs' hw hc
  have hd' := hd.comp ((contDiff_const (c := s)).prodMk contDiff_id)
  have he := (hp.density s (Icc_subset_Icc_right ht.2 hs')).velocity_pairing hc
    (hw i a) hd' (slice_compact hs s)
  simp only [Function.comp_def,Function.curry_apply,id_eq,slice_derivative hd] at he
  exact he

end FluxScore
end
end JabinWang.JFA
