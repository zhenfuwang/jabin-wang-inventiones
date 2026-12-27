import JabinWang.InviscidMollification

/-!
# Admissibility of weak empirical tests

The source may grow linearly in the external velocity. Spatial
regularity is expressed using bounded weak derivatives and an
integrable distributional heat operator on the time slab.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {σ τ t s C R L : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ}

structure SourceBound (F : Cell d → E) (b : ℝ × Cell d → ℝ) (R t : ℝ) : Prop where
  measurable : Measurable b
  bound : ∀ᵐ z ∂cellSlab d t, ‖b z‖ ≤ R * (1 + ‖F z.2‖)

omit [InnerProductSpace ℝ E] in
theorem SourceBound.integrable (h : SourceBound F b R t) (hp : ProbabilityData ρ t)
    (hs : s ∈ Icc 0 t) (i : Fin N)
    (hf : Integrable (fun z => F (z.2 i)) (particleLaw (jointVolume N d) ρ s)) :
    Integrable (b ∘ timePosition i) (particleLaw (jointVolume N d) ρ s) := by
  letI := hp.spacetime_finite hs.2
  exact (((integrable_const (1 : ℝ)).add hf.norm).const_mul R).mono'
    (h.measurable.comp (timePosition_measurable i)).aestronglyMeasurable
    ((particleLaw_ae_cell ρ hs h.bound).mono fun _ hz => hz i)

omit [InnerProductSpace ℝ E] in
theorem source_limit {U : ℕ → ℝ × Cell d → ℝ}
    (hu : ∀ n, SourceBound F (U n) R t)
    (hb : ∀ᵐ z ∂cellSlab d t, Tendsto (fun n => U n z) atTop (𝓝 (b z)))
    (hp : ProbabilityData ρ t) (hf : FieldCurrent ρ F t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), IntegralLimit (particleLaw (jointVolume N d) ρ s)
      (fun n => movingSum N (U n)) (movingSum N b) := by
  filter_upwards [hf, ae_restrict_mem measurableSet_Icc] with s hi hs
  letI := hp.spacetime_finite hs.2
  refine IntegralLimit.moving (U := U) fun i =>
    IntegralLimit.dominated (fun n =>
      ((hu n).measurable.comp (timePosition_measurable i)).aestronglyMeasurable)
      (((integrable_const (1 : ℝ)).add (hi i).norm).const_mul R) ?_ ?_
  · exact fun n => (particleLaw_ae_cell ρ hs (hu n).bound).mono fun _ hz => hz i
  · exact (particleLaw_ae_cell ρ hs hb).mono fun _ hz => hz i

theorem Solution.testing (e : OrthonormalBasis (Fin d) ℝ E)
    (h : Solution ρ w e F f K D τ t) (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) (hσ : τ = 0 → σ = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞)
    (hF : BoundedDivergence F f e) (hm : Measurable D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0)
    (hk : ∀ j, Measurable (K j)) (hkz : ∀ j, K j 0 = 0) :
    TestingData ρ w e F f K D σ τ t :=
  ((h.joint e.orthonormal hk).empirical ht e.orthonormal hkz).testing hτ hσ h0
    e.orthonormal hF hm hb hz (h.equation.field e h.toProbabilityData hF.measurable)

theorem TestingData.weak_test (h : TestingData ρ w e F f K D σ τ t) (ht : 0 ≤ t)
    (hv : LipschitzTest p a g C) (hw : WeakHeat σ g a b C t) (hb : SourceBound F b R t)
    (hk : PairLimit ρ K (fun n => testGradient (mollifiedTest p n)) g t) :
    Admissible ρ w e F f K D σ τ t ⟨Function.curry p, b, g⟩ := by
  obtain ⟨B, hu⟩ := hv.values t
  have hg := hv.gradients t
  refine h.limit (Q := fun n => smoothFields σ (mollifiedTest p n)) ht
    (fun n => h.smooth _ (hv.smooth n)) hu hg hk ?_
  filter_upwards [h.slabs, h.field, ae_restrict_mem measurableSet_Icc] with s hs hf hst
  exact hw.integralLimit hv.smooth hg h.probability hst hs (hv.time_limit h.probability hst)
    (fun i => hb.integrable h.probability hst i (hf i))

theorem TestingData.weak_of_current (h : TestingData ρ w e F f K D σ τ t) (ht : 0 ≤ t)
    (hv : LipschitzTest p a g C) (hw : WeakHeat σ g a b C t) (hb : SourceBound F b R t)
    (hk : PairCurrent ρ K t) :
    Admissible ρ w e F f K D σ τ t ⟨Function.curry p, b, g⟩ :=
  h.weak_test ht hv hw hb (hk.limit (hv.gradients t))

end JabinWang.Inviscid
