import JabinWang.JFA.GradientTangent

/-!
# Closure of pointwise polynomial bounds under weak derivative convergence
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open Metric JabinWang.Existence
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    {N d : ℕ} {M τ T L A k h δ θ : ℝ} {K : V → V → V}
    {p f g : Phase V → ℝ} {q : ℝ → Phase V → ℝ} {W : Phase V → Phase V}
    {e : OrthonormalBasis (Fin d) ℝ V} {dx dv : Measure V} {μ : Measure (Phase V)}
variable {I : Type*} {l : Filter I} {u : I → Phase V → ℝ}
    {S : Set (Phase V)} {C : ℝ} {v : Phase V → Phase V}

variable {w : Phase V → ℝ}

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem weighted_weak (h : Weak μ l u p) (hw : MemLp w ⊤ μ) :
    Weak μ l (fun i z => u i z * w z) (fun z => p z * w z) := by
  intro g hg
  simpa only [mul_assoc] using h _ (hg.mul' hw)

variable [l.NeBot] [IsLocallyFiniteMeasure μ] (hw : LocalWeak μ l u p)
    (hu : ∀ i, Regular μ W L A (u i)) (hp : Regular μ W L A p)
    (hr : ∀ i, RelativeBound μ (u i) w C)
include hw hu hp hr

theorem LocalWeak.relative_on (hs : MeasurableSet S) (hb : Bornology.IsBounded S)
    (hc : MemLp w ⊤ (μ.restrict S)) :
    ∀ᵐ z ∂μ.restrict S, ‖fderiv ℝ p z‖ ≤ p z * (C * w z) := by
  haveI : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let v := direction p
  have hv := direction_measurable p
  have hd := direction_bound p
  have hl := hw.derivative S hs hb v hv hd
  have hm := weighted_weak (hw.density S hs hb) (hc.const_mul C)
  have hi (f : Phase V → ℝ) (hf : Regular μ W L A f) :
      Integrable (fun z => fderiv ℝ f z (v z)) (μ.restrict S) :=
    (hf.directional hv hd _).integrable le_top
  have hj (f : Phase V → ℝ) (hf : Regular μ W L A f) :
      Integrable (fun z => f z * (C * w z)) (μ.restrict S) :=
    hf.integrable.integrableOn.mul_of_top_left (hc.const_mul C)
  simp_rw [← direction_value p]
  refine ae_le_of_forall_setIntegral_le (hi p hp) (hj p hp) fun s h _ =>
    le_of_tendsto_of_tendsto' (hl.on_set h) (hm.on_set h) fun i => ?_
  refine integral_mono_ae (hi _ (hu i)).integrableOn (hj _ (hu i)).integrableOn ?_
  filter_upwards [ae_restrict_of_ae (ae_restrict_of_ae (hr i))] with z hz
  refine le_trans ?_ hz
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (u i) z).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hd z)))

theorem LocalWeak.relative_limit (hc : Continuous w) : RelativeBound μ p w C := by
  have he (n : ℕ) : ∀ᵐ z ∂μ, z ∈ closedBall (0 : Phase V) (n:ℝ) →
      ‖fderiv ℝ p z‖ ≤ p z * (C * w z) := by
    rw [← ae_restrict_iff' measurableSet_closedBall]
    obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : Phase V) (n:ℝ)).exists_bound_of_continuousOn
      hc.continuousOn
    exact hw.relative_on hu hp hr measurableSet_closedBall isBounded_closedBall
      (memLp_top_of_bound hc.aestronglyMeasurable D ((ae_restrict_mem measurableSet_closedBall).mono
        fun z hz => hD z hz))
  filter_upwards [ae_all_iff.mpr he] with z hz
  obtain ⟨n,hn⟩ := exists_nat_gt (dist z 0)
  exact hz n (mem_closedBall.mpr hn.le)


end
end JabinWang.JFA.Split
