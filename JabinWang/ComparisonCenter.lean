import JabinWang.ComparisonProfile
import JabinWang.CenterSolution

/-!
# Centering a singular particle drift along a smooth profile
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

namespace Profile

/-- Choose bounded Sobolev derivatives while keeping the given smooth
density itself, including both traces. No flux law enters this choice. -/
theorem representative (h : Profile r c G) (ht : 0 < t)
    (W U) (e : Fin d → E) (F f) :
    let P := fields W U r
    let R := velocityData W U r e F f
    ∃ M Q, SobolevSlab r P t c M ∧ SobolevReference r r P Q R t c M := by
  intro P R
  obtain ⟨M, hM, hs⟩ := h.slab W U t
  obtain ⟨Q, hq, -⟩ := hs.fields hM (p := fun _ => True) (ae_of_all _ fun _ => trivial)
  have hd := (continuous_time_deriv h.test.smooth).measurable
  have he := h.time ht.le
  obtain ⟨v, hv⟩ := hs.withFields (R := R) ht hM hq he hd
    (h.slice 0).1.continuous.locallyIntegrable (h.time_integrable t)
  have ha : ∀ᵐ a ∂volume.restrict (Icc 0 t), v a = r a := by
    filter_upwards [hv.agree, ae_restrict_mem measurableSet_Icc] with a heq hat
    have hc : Continuous (v a) := hv.slab.continuous.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hat, trivial⟩)
    exact (Continuous.ae_eq_iff_eq volume hc (h.slice a).1.continuous).mp heq
  refine ⟨M, Q, hs, hq, ⟨h.test.smooth.continuous.continuousOn, hs.measurable,
      fun a _ => (h.slice a).2, hq.grad, hq.hess, hq.periodic, hd, ?_⟩,
    he, ae_eq_refl _, ae_of_all _ fun _ => ae_eq_refl _, ?_,
    fun a _ => ⟨h.lower a, h.mass a⟩⟩
  · filter_upwards [ha, hv.slab.spatial] with a heq hsp
    rwa [← heq]
  · intro a hat x y
    have eq (z : Cell d) : v a z = r a z :=
      Measure.eqOn_Icc_of_ae_eq volume ht.ne (ha.mono fun _ hu => congrFun hu z)
        (hv.slab.continuous.comp (continuousOn_id.prodMk continuousOn_const)
          (fun _ hu => ⟨hu, trivial⟩))
        (h.test.smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn hat
    rw [← eq x, ← eq y]
    exact hv.lipschitz a hat x y

/-- Center the original off-diagonal action at the comparison density.
It is enough that the density has an actual time derivative. -/
theorem centered (h : Profile r c G) (ht : 0 < t)
    (he : Orthonormal ℝ e) (hn : ∀ v : E, ‖v‖ ≤ ∑ j, |⟪v, e j⟫|)
    (hk : KernelSplit κ W U K) (hF : BoundedDivergence F f e)
    (hsol : UncenteredEntropySolution q w e F f W U τ t) :
    SingularEntropySolution q r w e (fields W U r) (velocityData W U r e F f) τ t := by
  let P := fields W U r
  let R := velocityData W U r e F f
  obtain ⟨M, Q, hs, hv⟩ := h.representative ht W U e F f
  have hg := h.grad W U
  have hfield := hF.distributional.externalField
  have hW (s) : (P s).V = translatedMatrix W := rfl
  have hU (s) : (P s).U = fun j x y => U j (x - y) := rfl
  have hR (a x) : R.drift a x = F x + meanVelocity W U r P e a x := rfl
  refine ⟨hsol.measurable, hsol.nonneg, hsol.mass, hsol.initial, hsol.entropy,
    hsol.fisherGradient he, ?_, ?_, ?_⟩
  · have hj := hsol.configuration_eq he hn hfield hk h.positive hs hg hW hU hR
    exact hsol.joint.congr_drift ht.le fun φ hφ => hj.mono fun _ ha => ha φ hφ
  · intro φ hφ
    have hm := hsol.moving_eq he hn hfield hk h.positive hs hg hW hU hR ht hv (h.time_integrable t)
    apply (hsol.moving φ hφ).congr_primitive
    filter_upwards [hm] with s ha
    dsimp only
    rw [ha φ hφ]
  · filter_upwards [hsol.dissipation, ae_restrict_mem measurableSet_Icc] with s hd hst
    dsimp only [velocityData, singularReference]
    rw [hfield.divergence_pairing q hst]
    exact hd

end Profile

end RoughReference

end JabinWang
