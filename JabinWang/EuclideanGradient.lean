import JabinWang.EuclideanFisher

/-!
# A space-time estimate for the Euclidean gradient
-/

namespace JabinWang
open MeasureTheory Set Filter Real
open scoped ENNReal Topology

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {t s c M B I L : ℝ}

theorem GradientSlab.euclidean_derivative (h : GradientSlab ρ w e t)
    (he : Orthonormal ℝ e) (hc : 0 < c) (ht : 0 ≤ t)
    (hs : ScoreSlab r t c M) (hv : ReferenceVersion r v t c) (hN : 0 < N) (hB : 0 ≤ B)
    (hu : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      eLpNorm (ρ s - productDensity N (r s)) 1 (Measure.pi fun _ => torusVolume d) ≤ ENNReal.ofReal B) :
    eLpNorm (jointVector w - jointVector (tensorGradient N e r)) 1
        (configurationMeasure (torusVolume d) N t) ≤
      ENNReal.ofReal (√t * √(N * fisherIntegral ρ w e r t) + t * B * (√N * (d * (M / c)))) := by
  let L := √N * (d * (M / c))
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hs.nonneg hc.le))
  have hq := hs.tensor he hc ht hv N
  have hd := jointVector_data h.data h.probability.integrable (h.probability.nonneg_prefix le_rfl)
  have hd' := jointVector_data hq.data hq.probability.integrable (hq.probability.nonneg_prefix le_rfl)
  have hi := hd.gradient.sub hd'.gradient
  have hj := (h.probability.integrable.sub hq.probability.integrable).norm
  obtain ⟨hcost, heq⟩ := h.joint_cost he hc hs hN
  obtain ⟨ha, hb⟩ := hd.residual_le (b := jointVector (canonicalScore N e r)) hcost
  have hl := h.probability.l1_integral_le hq.probability ht hB hu
  have hm : (∫ z, Function.uncurry ρ z ∂configurationMeasure (torusVolume d) N t) = t :=
    h.probability.integral_eq_time ht
  rw [hm, heq] at hb
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi]
  apply ENNReal.ofReal_le_ofReal
  refine (integral_mono_ae hi.norm (ha.add (hj.mul_const L)) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr (fun i : Fin N => hs.bound he hc i)] with z hz
    exact jointVector_residual w e r z (ρ z.1 z.2) hz
  · simp only [Pi.add_apply]
    rw [integral_add ha (hj.mul_const L), integral_mul_const]
    exact add_le_add hb (mul_le_mul_of_nonneg_right hl hL)

end JabinWang
