import JabinWang.ParticleSquare

/-!
# Score identities on observed positions

The ambient law can be a joint particle law or a product with an
independent reference position. Integration by parts against a
one-position test is inherited by either coordinate of a product.
-/

namespace JabinWang
open MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] {d N : ℕ}
  {μ : Measure Ω} {ν : Measure Λ}
  {X : Ω → Cell d} {Y : Λ → Cell d} {u : Fin d → Ω → ℝ} {v : Fin d → Λ → ℝ}

/-- An observed position has a density and integrable coordinate scores. -/
structure ScoreObservation (μ : Measure Ω) (X : Ω → Cell d) (u : Fin d → Ω → ℝ) : Prop where
  measurable : Measurable X
  ac : ∀ {p : Cell d → Prop}, (∀ᵐ x ∂volume, p x) → ∀ᵐ z ∂μ, p (X z)
  score : SpatialScore μ X u
  integrable : ∀ j, Integrable (u j) μ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {s : ℝ}

theorem JointScore.observation (hs : JointScore (particleSlice ρ s) w e)
    (i : Fin N) (hi : Integrable (w i) (particleSlice ρ s)) :
    ScoreObservation (particleSlice ρ s) (fun z => z.2 i) (fun j z => ⟪w i z, e j⟫) :=
  ⟨(measurable_pi_apply i).comp measurable_snd, particleSlice_spatial_ae ρ s i,
    hs.spatial i, fun _ => hi.inner_const _⟩

namespace ScoreObservation

theorem quasi (h : ScoreObservation μ X u) : QuasiMeasurePreserving X μ volume := by
  refine ⟨h.measurable, AbsolutelyContinuous.mk fun A hm hA => ?_⟩
  rw [Measure.map_apply h.measurable hm]
  have he : ∀ᵐ x ∂volume, x ∉ A := by simpa [ae_iff] using hA
  simpa [ae_iff, Set.preimage] using (h.ac he)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem fst (h : ScoreObservation μ X u) (ν : Measure Λ) [IsProbabilityMeasure ν] :
    ScoreObservation (μ.prod ν) (fun z => X z.1) (fun j z => u j z.1) := by
  refine ⟨h.measurable.comp measurable_fst, fun hp =>
    quasiMeasurePreserving_fst.ae (h.ac hp), ?_, fun j => (h.integrable j).comp_fst ν⟩
  intro j g hg
  have hi := ((hg.partial j).memLp_comp μ h.measurable).integrable le_top
  have hj : Integrable (fun z => u j z * g (X z)) μ :=
    (h.integrable j).mul_of_top_left (hg.memLp_comp _ h.measurable)
  simpa using (show (∫ z, cellPartial j g (X z.1) ∂μ.prod ν) =
      -(∫ z, u j z.1 * g (X z.1) ∂μ.prod ν) by
    rw [integral_prod _ (hi.comp_fst ν), integral_prod _ (hj.comp_fst ν)]
    simpa using h.score j _ hg)

theorem displacement (h : ScoreObservation μ X u) (hy : Measurable Y)
    {p : Cell d → Prop} (hp : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ z ∂μ.prod ν, p (X z.1 - Y z.2) := by
  have hq : QuasiMeasurePreserving (fun z : Ω × Λ => X z.1 - Y z.2) (μ.prod ν) volume := by
    refine QuasiMeasurePreserving.prod_of_left
      ((h.measurable.comp measurable_fst).sub (hy.comp measurable_snd)) (ae_of_all _ fun y => ?_)
    exact (measurePreserving_sub_right volume (Y y)).quasiMeasurePreserving.comp h.quasi
  exact hq.ae hp

end ScoreObservation
end JabinWang
