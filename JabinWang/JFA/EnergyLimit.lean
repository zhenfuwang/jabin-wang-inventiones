import JabinWang.JFA.GradientTangent

/-!
# Lower semicontinuity of the full exponential score integral

Exhaust phase space jointly in radius and tangent slope. Each
localized estimate passes through a weak limit of bounded tests.
Fatou's lemma gives both finiteness and the global bound.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open Metric
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
variable {I : Type*} {l : Filter I} {u : I → Phase V → ℝ}
    {S : Set (Phase V)} {C : ℝ} {v : Phase V → Phase V}
variable [l.NeBot] [IsLocallyFiniteMeasure μ] (hw : LocalWeak μ l u p)
    (hu : ∀ i, Regular μ W L A (u i)) (hp : Regular μ W L A p)
    (he : ∀ i, EnergyBound μ (u i) δ θ)
include hw hu hp he

theorem LocalWeak.energy_on (hs : MeasurableSet S) (hb : Bornology.IsBounded S)
    (hr : ∀ z ∈ S, |slopeAt δ p z| ≤ C) :
    IntegrableOn (energy δ p) S μ ∧ (∫ z in S, energy δ p z ∂μ) ≤ θ := by
  haveI : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let r := slopeAt δ p
  let a := fun z => Real.exp (r z) * (1-r z)
  let b := fun z => Real.exp (r z) * δ
  have hm : Measurable r := slopeAt_measurable δ hp.measurable
  have hi : MemLp r ⊤ (μ.restrict S) := memLp_top_of_bound hm.aestronglyMeasurable C
    ((ae_restrict_mem hs).mono fun z hz => by rw [Real.norm_eq_abs]; exact hr z hz)
  have hj : MemLp (fun z => Real.exp (r z)) ⊤ (μ.restrict S) :=
    memLp_top_of_bound hm.exp.aestronglyMeasurable (Real.exp C)
      ((ae_restrict_mem hs).mono fun z hz => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hr z hz)))
  have ha : MemLp a ⊤ (μ.restrict S) := ((memLp_top_const 1).sub hi).mul' hj
  have hc : MemLp b ⊤ (μ.restrict S) := hj.mul_const δ
  have hv := direction_measurable p
  have hd := direction_bound p
  rw [← affine_exact hp.nonneg δ]
  refine ⟨(affine_integral hp hv hd ha hc).1,
    le_of_tendsto' (hw.affine hu hp hs hb hv hd ha hc) fun i => ?_⟩
  exact (integral_mono (affine_integral (hu i) hv hd ha hc).1 (he i).integrable.integrableOn
    (affine_lower (hu i).nonneg hd (he i).positive.le r)).trans
    ((setIntegral_le_integral (he i).integrable
      (ae_of_all _ fun z => expCost_nonneg ((hu i).nonneg z) _)).trans (he i).bound)

theorem LocalWeak.energy_limit : EnergyBound μ p δ θ := by
  let K (n : ℕ) := closedBall (0 : Phase V) (n:ℝ) ∩ {z | |slopeAt δ p z| ≤ (n:ℝ)}
  have hm (n) : MeasurableSet (K n) := measurableSet_closedBall.inter
    (measurableSet_le (slopeAt_measurable δ hp.measurable).abs measurable_const)
  have hh (n : ℕ) := hw.energy_on hu hp he (hm n) (isBounded_closedBall.subset inter_subset_left)
    (C := n) (fun _ h => h.2)
  obtain ⟨i,hi⟩ := (Eventually.of_forall (f := l) he).exists
  suffices h : Integrable (energy δ p) μ ∧ (∫ z, energy δ p z ∂μ) ≤ θ from
    ⟨hi.positive,h.1,h.2⟩
  refine fatou_bound (ν := μ) (F := fun n => (K n).indicator (energy δ p))
    (fun n => (integrable_indicator_iff (hm n)).mpr (hh n).1)
    (fun n => ae_of_all _ fun z => indicator_nonneg
      (fun x _ => expCost_nonneg (hp.nonneg x) _) z)
    (energy_measurable δ hp.continuous) ?_ (B := θ)
    (fun n => by rw [integral_indicator (hm n)]; exact (hh n).2)
  · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max (dist z 0) |slopeAt δ p z|))] with n hn
    exact (indicator_of_mem (show z ∈ K n from ⟨mem_closedBall.mpr ((le_max_left _ _).trans hn),
      (le_max_right _ _).trans hn⟩) _).symm


end
end JabinWang.JFA.Split
