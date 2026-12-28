import JabinWang.ComparisonWeak
import JabinWang.FisherGronwall

/-!
# The all-time estimate on interior slabs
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
  {t s ξ θ β K G B c M ξ η : ℝ}

open Inviscid

variable {p a b : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {R₀ C L J : ℝ} {vₙ : ℕ → ℝ × Cell d → ℝ}
  {gₙ : ℕ → ℝ → Fin d → Cell d → ℝ}

open SingularFlow

open FirstOrder

variable {T : ℝ}

/-- Both sides are continuous after replacing entropy by its ceiling.
The almost-everywhere comparison therefore controls each endpoint. -/
theorem gronwall (N : ℕ) {H D : ℝ → ℝ} (ht : 0 < t) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hc : ContinuousOn H (Icc 0 t)) (hd : ContinuousOn D (Icc 0 t))
    (hn : ∀ s ∈ Icc 0 t, 0 ≤ D s)
    (ha : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      H s + D s ≤ H 0 + L * s + J * ∫ a in (0 : ℝ)..s, (H a + 1 / N)) :
    ∀ s ∈ Icc 0 t, H s + D s ≤ shiftedUpper N (H 0) J L s := by
  have hi : IntervalIntegrable (fun a => H a + 1 / N) volume 0 t :=
    (hc.intervalIntegrable_of_Icc ht.le).add intervalIntegrable_const
  have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le ht.le] at hp
  refine shiftedUpper_remainder N hJ hL hc hn ?_
  exact le_of_ae_le_Icc ht (hc.add hd).lowerSemicontinuousOn
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul hp)) ha

noncomputable def retained (q : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ) (ξ θ s : ℝ) : ℝ :=
  (ξ - θ / 2) * relativeInformation (jointVolume N d) q
    (densityScore q w) (sample e (quotientGradient p g)) s

theorem retained_continuous (hp : RegularDensity p g c B C) (hc : 0 < c)
    (he : Orthonormal ℝ e) (ht : 0 ≤ t) (hq : ProbabilityData q t)
    (hn : ∀ a x, 0 ≤ q a x) (hu : ∀ i, MemLp (densityScore q w i) 2
      (particleLaw (jointVolume N d) q t)) (ξ θ : ℝ) :
    ContinuousOn (retained q w e p g ξ θ) (Icc 0 t) :=
  continuousOn_const.mul (information_continuous (hp.score hc t) he ht hq hn hu)

/-- The comparison reduces to the same scalar estimate whenever the
limiting paired heat operator agrees with its prescribed primitive. -/
theorem Slab.estimate_of_bound (h : Slab q w e F f κ W U τ t)
    (hp : RegularDensity p g c B C) (hc : 0 < c)
    (hr : TraceReference (Function.curry p) t c)
    (hθ : 0 < θ) (hξ : Damping σ τ ξ η) (hle : θ / 2 ≤ ξ)
    (ha : BoundPrimitive q w e F f κ σ τ ξ η θ c G t p g
      (integrated q (prescribed κ e F f σ p g))) :
    let H := curve q (entropyCeiling q w f κ τ) (Function.curry p)
    ∀ s ∈ Icc 0 t, H s + retained q w e p g ξ θ s ≤
      shiftedUpper N (H 0) (quadraticGrowth κ θ c G) (η * (d * (G/c)) ^ 2) s := by
  have ht := right_mem_Icc.mpr h.positive.le
  have hi := retained_continuous hp hc h.basis h.positive.le h.probability h.testing.nonneg
    (h.testing.coordinates h.basis ht (h.finite t ht).fisher).1 ξ θ
  refine gronwall N h.positive (quadraticGrowth_nonneg κ hθ c G)
    (mul_nonneg hξ.nonneg (sq_nonneg _)) (h.continuous hr) hi ?_ ?_
  · intro s _
    exact mul_nonneg (sub_nonneg.mpr hle) (relativeInformation_nonneg _ _ _ _ s)
  · filter_upwards [ha] with s hs
    simpa only [ComparisonAt, sub_self, zero_div, add_zero] using hs

theorem Path.estimate (h : Path q w e F f κ W U τ t)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hp : RegularDensity p g c B C) (hc : 0 < c) (hC : 0 ≤ C)
    (hm : ∀ u, (∫ x, p (u,x) ∂torusVolume d) = 1)
    (hr : TraceReference (Function.curry p) t c) (hT : t < T)
    (hbal : HeatBalance p (source κ F f e p g) g σ T)
    (hb : SourceControl F (source κ F f e p g) R₀)
    (hg : Envelope g G) (hG : 0 ≤ G)
    (hθ : 0 < θ) (hξ : Damping σ τ ξ η) (hle : θ / 2 ≤ ξ) :
    let H := curve q (entropyCeiling q w f κ τ) (Function.curry p)
    ∀ s ∈ Icc 0 t, H s + retained q w e p g ξ θ s ≤
      shiftedUpper N (H 0) (quadraticGrowth κ θ c G) (η * (d * (G/c)) ^ 2) s := by
  have ha := h.balance (h.bound_rule hk hd hθ hξ c B C G) hp hc hC hm hT hbal hb hg hG
  exact h.toSlab.estimate_of_bound hp hc hr hθ hξ hle ha

end RoughReference

end JabinWang
