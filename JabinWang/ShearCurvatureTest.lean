import JabinWang.ShearSpeedEstimate
import JabinWang.TiltedEnvelope

/-!
# An exponential moment forced by the Hessian rate of Theorem 1
-/

namespace JabinWang

open MeasureTheory Filter Set Waves
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace ShearRegularity

variable {d : ℕ} {i : Fin d} {a b c B C M L T σ t p q : ℝ}
  {f g v z : Cell d → ℝ} {r : ℝ → Cell d → ℝ}

open FlowEnergy Inviscid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {κ : KernelDistribution d} {u : ℝ × Cell d → ℝ}
  {P : Fin d → Cell d → ℝ} {F : Cell d → E}

/-- Linear growth of the Hessian moments forces linear growth of the
moments of the shear. Use exponent n + 1 so that n = 1 is included. -/
theorem Profile.growth_of_curvature (hf : Profile i f) (hT : 0 < T) (ha : 0 < a)
    (hr : TorusReferenceData r T c) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (h : CompactFluxEquation κ (shear i e f) r e σ T)
    (h0 : r 0 =ᵐ[torusVolume d] datum i a) (hc : curvatureRate r T ≠ ⊤) :
    ∃ A : ℝ, 0 ≤ A ∧ LpGrowth (torusVolume d) (fun x => |f x|) A := by
  have hs := hessianSlope_of_size (P := kernelFields 0 0 (canonicalGrad r) (canonicalHess r))
    (canonicalHess_measurable hr.measurable) ((curvatureRate_finite_iff hr.measurable).mp hc)
  obtain ⟨G,hw⟩ := SingularFlow.first_order hr
  obtain ⟨t,ht,hh⟩ := hf.estimate hT ha hw he hk hd h h0
  let L := (densityHessianSize r T).toReal
  let A := a/4/t + cost κ G (d*G)
  let D := (d : ℝ) * (|σ| * L)
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hD : 0 ≤ D := by unfold D; positivity
  have hA : 0 ≤ A := add_nonneg (by have := ht.1; positivity)
    (cost_nonneg κ hw.density_nonneg (mul_nonneg (Nat.cast_nonneg _) hw.gradient_nonneg))
  have hK : 0 < k * (a/4) := mul_pos k_pos (by positivity)
  refine ⟨(A + 2 * D) / (k * (a/4)), by positivity, fun n hn => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpq := Real.HolderConjugate.conjExponent (show 1 < (n : ℝ) + 1 by linarith)
  obtain ⟨hi,hb⟩ := hh _ _ (d * (|σ| * ((n+1) * L))) hpq (by positivity)
    (DiffusionTest.growth hr hs hpq i σ)
  have hle : (n : ℝ≥0∞) ≤ ENNReal.ofReal ((n:ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨(hi.mono_exponent hle).norm, ?_⟩
  change (eLpNorm (fun x => ‖f x‖) (n : ℝ≥0∞) (torusVolume d)).toReal ≤ _
  rw [eLpNorm_norm, ← mul_div_assoc]
  refine (ENNReal.toReal_mono hi.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hle hi.aestronglyMeasurable)).trans (hb.trans ?_)
  apply div_le_div_of_nonneg_right _ hK.le
  change A + d * (|σ| * ((n+1) * L)) ≤ _
  rw [show (d : ℝ) * (|σ| * ((n+1) * L)) = (n+1) * D by unfold D; ring]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hn') hA, mul_nonneg (sub_nonneg.mpr hn') hD]

theorem Profile.exp_of_curvature (hf : Profile i f) (hT : 0 < T) (ha : 0 < a)
    (hr : TorusReferenceData r T c) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (h : CompactFluxEquation κ (shear i e f) r e σ T)
    (h0 : r 0 =ᵐ[torusVolume d] datum i a) (hc : curvatureRate r T ≠ ⊤) :
    ∃ b : ℝ, 0 < b ∧ Integrable (fun x => Real.exp (b * |f x|)) (torusVolume d) := by
  obtain ⟨A,hA,hg⟩ := hf.growth_of_curvature hT ha hr he hk hd h h0 hc
  exact hg.small_exp (fun _ => abs_nonneg _) hA

end ShearRegularity

end JabinWang
