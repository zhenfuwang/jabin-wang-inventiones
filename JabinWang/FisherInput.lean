import JabinWang.IntrinsicFisher

/-!
# The relative Fisher estimate with a prescribed weak gradient

All quantities in this bound can be computed from the input density,
its gradient in Definition 2, and the original reference. No selected
trace appears in the estimate.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c θ H S s : ℝ} {P : Set ℝ}

namespace CompactEntropySolution

variable (hN : 0 < N) (ht : 0 < t) (hc : 0 < c) (e : OrthonormalBasis (Fin d) ℝ E)
  (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
  (hr : TorusReference r t c P) (hp : referenceExponent d ∈ P)
  (heq : CompactFluxEquation κ F r e σ t) (h : CompactEntropySolution ρ w e F f κ σN t)
include hN ht hc hk hd hF hr hp heq h

theorem information_bound (hσN : 0 < σN)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞)
    (hθ : 0 < θ) (hle : θ ≤ σN) (hs : s ∈ Icc 0 t) :
    let G := FirstOrder.size r t
    let L := d * (G / c)
    let H₀ := (particleKL (torusVolume d) (ρ 0) (r 0)).toReal
    (diffusionWeight σ σN - θ / 2) * fisherIntegral ρ w e r s ≤
      shiftedUpper N H₀ (FirstOrder.quadraticGrowth κ θ c G) (viscosityRate σ σN L) s := by
  intro G L H₀
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e hk hd hF hr hp heq
  have hz := hv.toReferenceVersion
  obtain ⟨hi, he⟩ := hz.initial_kl ht.le hN h.toProbabilityData
  have ha := hi.mp h0
  obtain ⟨q, w', hq, _⟩ := theorem1_endpoints hN ht hσN e hk hd hF ha ⟨w, h⟩
  have hb := hq.fisher_estimate hN ht hσN hc e hk hd hF ha hr hp heq hz
  have hw' := hq.solution.toCompactEntropySolution.congr hq.version.symm
  have hu := h.fisher_unique ht hσN e hk hd hF ha hw' r hs.2
  obtain ⟨_, htr⟩ := hq.traces
  have hn := particleEntropy_nonneg (htr.nonneg s) (htr.mass s hs) (hv.pos hs)
    (hv.density _ hs).2 (htr.reference_endpoint hz.toTraceReference hs).integrable_log_ratio
  have hg := add_nonneg hn (div_nonneg (hb.defect.nonneg _ hs) (Nat.cast_nonneg N))
  rw [hu]
  unfold H₀
  rw [he]
  exact (le_add_of_nonneg_left hg).trans (hb.bound θ hθ hle s hs)

theorem information_uniform (hθ : 0 < θ) (hle : θ ≤ σN)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞) (hs : s ∈ Icc 0 t) :
    let G := FirstOrder.size r t
    let L := d * (G / c)
    let H₀ := (particleKL (torusVolume d) (ρ 0) (r 0)).toReal
    θ / 4 * fisherIntegral ρ w e r s ≤
      shiftedUpper N H₀ (FirstOrder.quadraticGrowth κ (θ / 2) c G) (viscosityRate σ σN L) t := by
  intro G L H₀
  have hσN := hθ.trans_le hle
  have hb := h.information_bound hN ht hc e hk hd hF hr hp heq hσN h0
    (half_pos hθ) ((half_le_self hθ.le).trans hle) hs
  have hwt : θ / 4 ≤ diffusionWeight σ σN - θ / 2 / 2 := by
    linarith only [hle, half_le_diffusionWeight σ hσN.le]
  exact (mul_le_mul_of_nonneg_right hwt (fisherIntegral_nonneg ρ w e r s)).trans
    (hb.trans (shiftedUpper_time ENNReal.toReal_nonneg
      (FirstOrder.quadraticGrowth_nonneg _ (half_pos hθ) _ _) (viscosityRate_nonneg _ _ hσN) hs))

theorem information_rate (hθ : 0 < θ) (hle : θ ≤ σN)
    (hH : 0 ≤ H) (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≤ ENNReal.ofReal (H / N))
    (hS : (σ - σN) ^ 2 ≤ S / N) (hs : s ∈ Icc 0 t) :
    fisherIntegral ρ w e r s ≤ (4 * fisherRateConstant r κ t c θ H S / θ) / N := by
  have hi := (ENNReal.toReal_mono ENNReal.ofReal_ne_top h0).trans_eq
    (ENNReal.toReal_ofReal (by positivity : 0 ≤ H / N))
  have hb := h.information_uniform hN ht hc e hk hd hF hr hp heq hθ hle
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0) hs
  have hx := hb.trans (shiftedUpper_rate ht.le hθ hle hi hS)
  refine (le_div_iff₀' (by positivity : 0 < θ / 4)).mpr hx |>.trans_eq ?_
  unfold fisherRateConstant
  ring

end CompactEntropySolution
end JabinWang
