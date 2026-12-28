import JabinWang.ComparisonSigned
import JabinWang.ComparisonWeak

/-!
# The signed identity for a smooth comparison profile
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

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open FirstOrder

variable {μ : Measure (State N d)}

theorem Slab.interaction_rate (h : Slab q w e F f κ W U τ t)
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C) :
    HasRate q t (transposed W U p g (densityScore q w) e) := by
  have ha : Approximation (fun _ => p) (fun _ => g) p g c B C t :=
    ⟨hc, hC, fun _ => hp, hp, fun _ => tendsto_const_nhds,
      ae_of_all _ fun _ _ => tendsto_const_nhds⟩
  have hs := right_mem_Icc.mpr h.positive.le
  have hu := (h.testing.coordinates h.basis hs (h.finite t hs).fisher).1
  have hi := (ha.transposed_limit h.split h.probability hs hu e).1
  exact hi.rate h.testing.measurable h.testing.nonneg

set_option maxHeartbeats 750000 in
theorem Slab.signed_profile {Z : ℝ → ℝ} (h : Slab q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hr : Profile r c G)
    (hp : RegularDensity (Function.uncurry r) (testGradient (Function.uncurry r)) c B C)
    (hC : 0 ≤ C) (σ : ℝ) (hz : Steps q w e F f W U τ t r Z) :
    SignedPrimitive q w e F f κ W U σ τ t (Function.uncurry r) (testGradient (Function.uncurry r))
      (fun s => integrated q (heatOperator σ (fun z => Real.log (r z.1 z.2))) s + Z s) := by
  let P := fields W U r
  let R := velocityData W U r e F f
  let p := Function.uncurry r
  let g := testGradient p
  let u := densityScore q w
  have hK := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (kernelNorm_nonneg κ)
  obtain ⟨_, _, _, hv⟩ := hr.representative h.positive W U e F f
  have hend := h.endpoint (hv.traceReference hr.positive)
  unfold Steps at hz
  have htr := hr.transpose h.basis h.split h.testing
  have hrate := h.interaction_rate hp hr.positive hC
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr h.particles).ne'
  have h₀ := hend 0 (left_mem_Icc.mpr h.positive.le)
  unfold SignedPrimitive
  filter_upwards [hz, ae_restrict_mem measurableSet_Icc] with s hs hst
  haveI := h.probability.spacetime_finite hst.2
  have ht := hend s hst
  have hdef := h.testing.weak_defect (R := R) h.particles h.basis h.split h.field hst
    (h.finite s hst).fisher rfl r P τ
  simp only [weakIntegralsAt, materialEquation, mul_div_cancel_left₀ _ hn] at hdef
  have hi := (hs.identity hst.1 h.basis hK h.testing.measurable h.testing.nonneg
    (fun a _ => ⟨hr.pos a, (hr.slice a).1.continuous.measurable, hr.mass a⟩)
    (fun a _ => hr.bounds h.split a) h₀ ht hdef σ).2.2
  have he : (∫ a in (0 : ℝ)..s, reducedInteraction (torusVolume d) q r u e P a) =
      transposed W U p g u e (particleLaw (jointVolume N d) q s) := by
    rw [hrate.integral s hst]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hst.1]
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hst.2)) htr
  dsimp only at hi
  rw [hr.residual_eq hst h.basis hk hd hK h.split h.field hs σ, error,
    sub_add_eq_add_sub, hr.score, add_div, he] at hi
  dsimp only [production, Function.curry_uncurry]
  rw [curve_eq ht, curve_eq h₀, h.defect.initial, zero_div, add_zero]
  dsimp only [p, g, u, jointVolume, Function.uncurry] at hi ⊢
  linarith only [hi]

theorem Path.signed_profile (h : Path q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hr : Profile r c G)
    (hp : RegularDensity (Function.uncurry r) (testGradient (Function.uncurry r)) c B C)
    (hC : 0 ≤ C) (σ : ℝ) :
    Signed q w e F f κ W U σ τ t (Function.uncurry r) (testGradient (Function.uncurry r))
      (heatOperator σ (fun z => Real.log (r z.1 z.2))) := by
  simpa only [Signed,Pi.zero_apply,add_zero] using
    h.toSlab.signed_profile hk hd hr hp hC σ (h.steps hr)

theorem Path.signed_rule (h : Path q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hC : 0 ≤ C) (σ c B G : ℝ) :
    Rule q σ t c B C G (Signed q w e F f κ W U σ τ t) :=
  ⟨fun hv hp => h.signed_profile hk hd hv hp hC σ,
    fun ha _ hu hb => ha.signed h hk hd hu hb⟩

end RoughReference

end JabinWang
