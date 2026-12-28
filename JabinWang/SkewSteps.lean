import JabinWang.SkewPath

/-!
# Testing the skew particle equation against smooth logarithmic products
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A : Potential d} {φ : SpaceTime N d → ℝ} {η : ℝ → ℝ}
  {K θ ξ β : ℝ}

variable {l : ℝ × Cell d → ℝ}

open RoughReference FirstOrder
variable {M L ξ₀ C₀ R₀ : ℝ}

open RoughReference.Profile

set_option maxHeartbeats 750000 in
/-- The additional term is evaluated against the actual weak gradient.
Centering of the singular kernel is independent of this term. -/
theorem Path.steps (h : Path A q w e F f κ W U τ t) (hr : Profile r c G) :
    Steps q w e F f W U τ t r (correction A w e r) := by
  unfold Steps
  intro P R u
  let S := testData e r
  let m := base N d
  have he := h.basis
  have hadm : (torusTests N e).admissible (S.lift N) :=
    ⟨_,hr.log_test.smooth,hr.log_test.periodic,rfl⟩
  obtain ⟨_,_,_,hv⟩ := hr.representative h.positive W U e F f
  have hend := h.endpoint (hv.traceReference hr.positive)
  have ht := h.testing
  filter_upwards [h.centering hr,h.current,ae_restrict_mem measurableSet_Icc] with s hc hf hst
  let μ := particleLaw m q s
  haveI : IsFiniteMeasure μ := h.probability.spacetime_finite hst.2
  have hg := (h.finite s hst).fisher.gradient hst ht.measurable ht.nonneg ht.mass he ht.gradient
  obtain ⟨hu,hsc⟩ := hg.score ht.measurable ht.nonneg
  have hi := hr.drift hst he h.split h.field hf
  have hends : ∀ a ∈ ({0,s} : Set ℝ), EntropyEndpoint m (q a) (productDensity N (r a)) := by
    rintro a (rfl|ha)
    · exact hend _ (Set.left_mem_Icc.mpr h.positive.le)
    · rw [Set.mem_singleton_iff.mp ha]
      exact hend _ hst
  have hcl := hr.closure he W U F f hends hi
  have H := particleLaw_time m q s
  have hgrad := hsc.gradient hu he H _ hadm
  refine ⟨hu,hr.actions h.positive hst he h.split h.field ht.measurable ht.nonneg ht.mass hu hsc,
    ae_of_all _ fun _ _ => rfl,?_,hcl,?_⟩
  · rintro _ ⟨n,k,rfl⟩
    have ha := material_action (r := r) (P := P) (e := e) (u := u) (R := R) μ S
      (fun i => ((time_test hr.log_test).top H i).integrable le_top)
      (fun i => integrable_inner_of_top (hi i) (hr.log_test.vector_top H e i))
    have hw := (h.equation s hst).lift hr.log_test he hf
    change weakPairing m (q s) ((S.lift N).value s) - weakPairing m (q 0) ((S.lift N).value 0) =
      (∫ z, (S.lift N).dt z ∂μ) + kernelParticleDrift μ F κ e (S.lift N) +
        τ * testTrace μ ((torusTests N e).hessian (S.lift N)) + correction A w e r s at hw
    erw [hc _ hadm,hgrad,mul_neg,← sub_eq_add_neg,sub_add_eq_add_sub] at hw
    dsimp only
    rw [← add_assoc]
    exact hw.trans (congrArg (fun y => y + correction A w e r s -
      τ * scoreCross μ u (S.lift N).grad) ha.symm)
  · rintro _ ⟨n,k,rfl⟩
    exact hgrad

end Skew

end

end JabinWang
