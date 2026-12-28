import JabinWang.ComparisonTest

/-!
# The material weak step without assuming the reference equation
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

namespace RoughReference

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P Q : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

namespace Profile

set_option maxHeartbeats 600000 in
/-- The same density is used in the centered weak equation and the
spatial bound. The external velocity only enters through its current. -/
theorem steps (h : Profile r c G) (ht : 0 < t)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    (hsol : UncenteredEntropySolution q w e F f W U τ t)
    (hend : ∀ a ∈ Icc 0 t, EntropyEndpoint (Measure.pi fun _ => torusVolume d) (q a)
      (productDensity N (r a))) :
    let P := fields W U r
    let R := velocityData W U r e F f
    let u := densityScore q w
    ∀ᵐ s ∂volume.restrict (Icc 0 t), Step q r u e P R (tests N e r R)
      τ s (empiricalDivergence q u e P s) := by
  intro P R u
  let A := testData e r
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hadm : (torusTests N e).admissible (A.lift N) :=
    ⟨_, h.log_test.smooth, h.log_test.periodic, rfl⟩
  have hweak := ((h.centered ht he hn hk hF hsol).onTests he).along ht.le
    (S := fun _ => A.lift N) (fun _ => hadm)
  have hcurrent := hsol.current.integrable_field hsol.measurable hsol.nonneg hF.measurable hn
  filter_upwards [hweak, hcurrent, hsol.fisherGradient he, ae_restrict_mem measurableSet_Icc]
    with s hs hf hg hst
  haveI : IsFiniteMeasure (particleLaw m q s) := particleLaw_finite hsol.measurable hsol.nonneg
    (fun a ha => hsol.mass a (Icc_subset_Icc_right hst.2 ha))
  obtain ⟨hu, hsc⟩ := hg.score hsol.measurable hsol.nonneg
  have hi := h.drift hst he hk hF hf
  have hends : ∀ a ∈ ({0,s} : Set ℝ), EntropyEndpoint m (q a) (productDensity N (r a)) := by
    rintro a (rfl|ha)
    · exact hend _ (left_mem_Icc.mpr ht.le)
    · rw [mem_singleton_iff.mp ha]
      exact hend _ hst
  have hcl := h.closure he W U F f hends hi
  refine ⟨hu, h.actions ht hst he hk hF hsol.measurable hsol.nonneg hsol.mass hu hsc,
    ae_of_all _ fun _ _ => rfl, ?_, hcl, ?_⟩
  · rintro _ ⟨n, k, rfl⟩
    have H := particleLaw_time m q s
    have ha := material_action (r := r) (P := P) (e := e) (u := u) (R := R)
      (particleLaw m q s) A
      (fun i => ((time_test h.log_test).top H i).integrable le_top)
      (fun i => integrable_inner_of_top (hi i) (h.log_test.vector_top H e i))
    simp only [add_zero]
    exact (hs.1 _ ⟨0, rfl⟩).trans (congrArg (· - _) ha.symm)
  · rintro _ ⟨n, k, rfl⟩
    exact hs.2 (A.lift N) ⟨0, rfl⟩

end Profile

end RoughReference

end JabinWang
