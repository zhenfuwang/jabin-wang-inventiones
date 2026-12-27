import JabinWang.Theorem1W1Rate

/-!
# A uniform Fisher bound without a specified rate of convergence
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p : ℝ × Cell d → ℝ} {B' C : ℝ}

open FirstOrder
open RoughReference

variable {T : ℝ}

/-- Uniform control on the whole time interval, with arbitrary finite
initial entropy. The diffusion threshold is independent of the particle count. -/
theorem theorem1_w1_information_uniform (hN : 0 < N) (hT : 0 < T) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : CompactEntropySolution ρ w e F f κ τ T)
    (hθ : 0 < θ) (hle : θ ≤ τ)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞) (hs : s ∈ Icc 0 T) :
    let G := FirstOrder.size r T
    let L := d * (G / c)
    let H₀ := (particleKL (torusVolume d) (ρ 0) (r 0)).toReal
    θ / 4 * fisherIntegral ρ w e r s ≤
      shiftedUpper N H₀ (FirstOrder.quadraticGrowth κ (θ / 2) c G) (viscosityRate σ τ L) T := by
  intro G L H₀
  have hτ := hθ.trans_le hle
  obtain ⟨v,hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  obtain ⟨q,w',_,hw,_,_,hu⟩ := hv.estimate hN hτ ⟨w,hsol⟩
  obtain ⟨hq,_,hb⟩ := hu h0
  obtain ⟨hi, he⟩ := hv.initial_kl hT.le hN hsol.toProbabilityData
  rw [hsol.fisher_unique hT hτ e hk hd hF (hi.mp h0) hw r hs.2]
  obtain ⟨_,htr⟩ := hq.traces
  have hn := particleEntropy_nonneg (htr.nonneg s) (htr.mass s hs) (hv.pos hs)
    (hv.density _ hs).2 (htr.reference_endpoint hv.toTraceReference hs).integrable_log_ratio
  have hg := add_nonneg hn (div_nonneg (hb.defect.nonneg s hs) (Nat.cast_nonneg N))
  have hwt : θ / 4 ≤ diffusionWeight σ τ - θ / 2 / 2 := by
    linarith only [hle, half_le_diffusionWeight σ hτ.le]
  have hh := (hb.fisher hτ).bound _ (half_pos hθ) ((half_le_self hθ.le).trans hle) s hs
  unfold FirstOrder.quadraticUpper at hh
  rw [← he] at hh
  exact (mul_le_mul_of_nonneg_right hwt (fisherIntegral_nonneg ρ w' e r s)).trans
    ((le_add_of_nonneg_left hg).trans (hh.trans (shiftedUpper_time ENNReal.toReal_nonneg
      (FirstOrder.quadraticGrowth_nonneg _ (half_pos hθ) _ _) (viscosityRate_nonneg _ _ hτ) hs)))

end JabinWang
