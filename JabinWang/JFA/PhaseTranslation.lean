import JabinWang.JFA.Translation
import JabinWang.JFA.StrongVlasov

/-!
# W¹,¹ bounds at weak traces

The L¹ bounds on the two weak gradients are required only at almost
every time. Weak continuity on compact smooth tests transfers the
translation estimate to the initial trace.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V} {μ : Measure (Phase V)}
  {q : ℝ → Phase V → ℝ} {K : V → V → V} {X : Point V → V} {S : ℝ → Phase V → V}
  {σ T C : ℝ}

/-- The L∞ in time, W¹,¹ in phase space part of the regularity
hypothesis. The L¹ norm of the density itself is fixed by its mass. -/
def GradientMass (μ : Measure (Phase V)) (q : ℝ → Phase V → ℝ)
    (X : Point V → V) (S : ℝ → Phase V → V) (T : ℝ) : Prop :=
  ∃ C ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 T),
    Integrable (fun z => X (t,z)) μ ∧ Integrable (fun z => velocityGradient q S (t,z)) μ ∧
    (∫ z, ‖X (t,z)‖ ∂μ) + (∫ z, ‖velocityGradient q S (t,z)‖ ∂μ) ≤ C

theorem variation_phase {f : Phase V → ℝ} {A B : Phase V → V}
    (hf : Integrable f μ) (ha : Integrable A μ) (hb : Integrable B μ)
    (hc : (∫ z, ‖A z‖ ∂μ) + (∫ z, ‖B z‖ ∂μ) ≤ C)
    (hx : ∀ v, WeakPartial μ f (fun z => ⟪A z,v⟫) (v,0))
    (hv : ∀ v, WeakPartial μ f (fun z => ⟪B z,v⟫) (0,v))
    (h : Phase V) : TestVariation μ f h (C * ‖h‖) := by
  have hi {G : Phase V → V} (hg : Integrable G μ) {v : V} {u : Phase V}
      (hle : ‖v‖ ≤ ‖h‖) (hw : WeakPartial μ f (fun z => ⟪G z,v⟫) u) :
      TestVariation μ f u ((∫ z, ‖G z‖ ∂μ) * ‖h‖) := by
    refine (variation_of_weakPartial hf (hg.inner_const v) hw).mono ?_
    rw [← integral_mul_const]
    refine integral_mono (hg.inner_const v).norm (hg.norm.mul_const _) fun z => ?_
    exact (norm_inner_le_norm (𝕜 := ℝ) (G z) v).trans
      (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
  have hh := hi ha (show ‖h.1‖ ≤ ‖h‖ by rw [Prod.norm_def]; exact le_max_left _ _) (hx h.1)
  have hh' := hi hb (show ‖h.2‖ ≤ ‖h‖ by rw [Prod.norm_def]; exact le_max_right _ _) (hv h.2)
  have he : (h.1,(0:V)) + (0,h.2) = h := by simp
  have ht := hh.add hh'
  rw [he,← add_mul] at ht
  exact ht.mono (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

variable [μ.IsAddHaarMeasure]

theorem StrongVlasov.translation (hq : StrongVlasov μ K e q X S σ T)
    (hc : TestContinuity μ q T) (hi : GradientMass μ q X S T) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, Translation μ (q t) C := by
  obtain ⟨C,hC,hg⟩ := hi
  refine ⟨C,hC,fun t ht => translation_of_testVariation (hq.path.density t ht).measurable
    (hq.path.density t ht).integrable ?_⟩
  intro h ψ hd hs hb
  have he := hc.spatial hq.path (ψ := fun z => ψ (z+h))
    (hd.comp (contDiff_id.add contDiff_const)) (hs.comp_homeomorph (Homeomorph.addRight _))
  refine le_of_ae_le_Icc hq.positive
    ((he.sub (hc.spatial hq.path hd hs)).norm.lowerSemicontinuousOn) continuousOn_const ?_ t ht
  filter_upwards [ae_restrict_mem measurableSet_Icc,hg,hq.dx,hq.dv] with s hs' hh hx hv
  exact variation_phase (hq.path.density s hs').integrable hh.1 hh.2.1 hh.2.2 hx (fun v => by
    simpa only [velocityGradient,real_inner_smul_left] using hv v) h ψ hd hs hb

end
end JabinWang.JFA
