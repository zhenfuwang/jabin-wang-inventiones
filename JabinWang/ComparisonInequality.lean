import JabinWang.ComparisonCurve
import JabinWang.ComparisonDamping

/-!
# Relative Fisher information for a comparison with a signed error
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
  {t s σ τ θ β K G B c M ξ η : ℝ}

/-- An integral comparison before passing to the limit or applying
Grönwall. Only its final scalar error still involves time derivatives. -/
def ComparisonAt (q : ℝ → (Fin N → Cell d) → ℝ) (A : ℝ → ℝ) (r : ℝ → Cell d → ℝ)
    (u b : Fin N → ℝ × (Fin N → Cell d) → E) (ξ η β L J error s : ℝ) : Prop :=
  let C := curve q A r
  C s + (ξ - β) *
      relativeInformation (Measure.pi fun _ => torusVolume d) q u b s + error / N ≤
    C 0 + η * L ^ 2 * s + J * ∫ a in (0 : ℝ)..s, (C a + 1 / N)

variable {δ J L : ℝ} {T : LiouvilleTests (Cell d) E N d}

set_option maxHeartbeats 800000 in
theorem Step.comparison {Z : ℝ} (h : Step q r u e P R T τ s δ Z)
    (hN : 0 < N) (hJ : 0 ≤ J) (hs : 0 ≤ s) (he : Orthonormal ℝ e)
    (hK : 0 ≤ K) (hm : Measurable (Function.uncurry q)) (hp : ∀ a x, 0 ≤ q a x)
    (hn : ∀ a ∈ Icc 0 s, (∫ x, q a x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hr : ∀ a ∈ Icc 0 s, (∀ x, 0 < r a x) ∧ Measurable (r a) ∧ (∫ x, r a x ∂torusVolume d) = 1)
    (hP : ∀ a ∈ Icc 0 s, (P a).FirstOrderBounds K G)
    (hend : ∀ a ∈ Icc 0 s, EntropyEndpoint (Measure.pi fun _ => torusVolume d) (q a)
      (productDensity N (r a)))
    (hd : let m := Measure.pi (fun _ : Fin N => torusVolume d)
          let μ := particleLaw m q s
          logPairing m (q s) (q s) + entropyDefect q w f κ τ s = logPairing m (q 0) (q 0) -
            (∫ z, liftSum N R.divF z ∂μ) - δ - τ * scoreEnergy μ u)
    (hz : entropyDefect q w f κ τ 0 = 0)
    (hpos : ∀ a ∈ Icc 0 s, 0 ≤ entropyDefect q w f κ τ a)
    (hv : ∀ (i : Fin N) a, a ∈ Icc 0 s → ∀ x, ‖referenceScore e r P i (a, x)‖ ≤ L)
    (hc : ContinuousOn (curve q (entropyCeiling q w f κ τ) r) (Icc 0 s))
    (hred : ∀ᵐ a ∂volume.restrict (Icc 0 s), SpatialEstimate (torusVolume d) q r u e P β K J a)
    (hξ : Damping σ τ ξ η) :
    ComparisonAt q (entropyCeiling q w f κ τ) r u (referenceScore e r P)
      ξ η β L (J * (K + K ^ 2)) (residual q r P e R σ s + Z) s := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  let b := referenceScore (N := N) e r P
  let C := curve q (entropyCeiling q w f κ τ) r
  let A := J * (K + K ^ 2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hs0 := left_mem_Icc.mpr hs
  have hss := right_mem_Icc.mpr hs
  obtain ⟨hb, hI, hid⟩ := h.identity hs he hK hm hp hr hP (hend 0 hs0) (hend s hss) hd σ
  have hdiff := hξ.bound hN hs hm hp hn h.particle hb hv
  obtain ⟨hrel, hf⟩ := scoreEnergy_sub_eq_integral_spatialFisher hs hm hp h.particle hb
  have heq : relativeInformation m q u b s =
      ∫ a in (0 : ℝ)..s, spatialFisher m q (u - b) a := hrel
  have hi := ae_integrable_spatial_score (u := u - b) hm hp (fun i => (h.particle i).sub (hb i))
  have hC : IntervalIntegrable (fun a => C a + 1 / N) volume 0 s :=
    (hc.intervalIntegrable_of_Icc hs).add intervalIntegrable_const
  have hbound := intervalIntegral.integral_mono_ae_restrict hs
    (hI.sub (hf.const_mul β)) (hC.const_mul A) (by
      filter_upwards [hred, hi, ae_restrict_mem measurableSet_Icc] with a ha hi' has
      refine (ha _ le_rfl (hend a has) hi').trans (mul_le_mul_of_nonneg_left
        (add_le_add ?_ le_rfl) hA)
      unfold C
      rw [curve_eq (hend a has)]
      exact le_add_of_nonneg_right (div_nonneg (hpos a has) (Nat.cast_nonneg N)))
  rw [intervalIntegral.integral_sub hI (hf.const_mul β), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← heq] at hbound
  change C s + (ξ - β) * relativeInformation m q u b s +
    (residual q r P e R σ s + Z) / N ≤ C 0 + η * L ^ 2 * s +
    A * ∫ a in (0 : ℝ)..s, (C a + 1 / N)
  have h0 : C 0 = particleEntropy (torusVolume d) (q 0) (r 0) := by
    rw [show C 0 = _ from curve_eq (hend 0 hs0) w f κ τ, hz, zero_div, add_zero]
  rw [h0, show C s = _ from curve_eq (hend s hss) w f κ τ]
  rw [add_div] at hid
  dsimp only [b, m] at *
  linarith only [hid, hdiff, hbound]

end RoughReference

end JabinWang
