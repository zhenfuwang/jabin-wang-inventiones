import JabinWang.ShearTimeProbe
import JabinWang.SingularSobolev

/-!
# A quantitative converse to regularity propagation for a shear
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

/-- Recovery of the shear speed. One prefix works for every exponent.
The density amplitude cancels in the contribution of the time trace. -/
theorem Profile.estimate (hf : Profile i f) (hT : 0 < T) (ha : 0 < a)
    (hr : W1Reference r T c B C) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (h : CompactFluxEquation κ (shear i e f) r e σ T)
    (h0 : r 0 =ᵐ[torusVolume d] datum i a) :
    ∃ t ∈ Ioc 0 T, ∀ (p q M : ℝ), p.HolderConjugate q → 0 ≤ M →
      (∀ᵐ s ∂volume.restrict (Icc 0 T), DiffusionTest (r s) i σ q M) →
      MemLp f (ENNReal.ofReal p) (torusVolume d) ∧
        (eLpNorm f (ENNReal.ofReal p) (torusVolume d)).toReal ≤
          (a/4/t + cost κ B (d*C) + M) / (k * (a/4)) := by
  obtain ⟨u,hu,heq⟩ := SingularFlow.select hr hT he (hf.divergence he) hk h
  obtain ⟨t,ht,hc⟩ := initial_interval hu hT ha h0
  refine ⟨t,ht,fun p q M hpq hM hσ => ?_⟩
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have ht' := ht.1
  have hk' := k_pos
  have hb := cost_nonneg κ hr.density_nonneg hC
  have hp : 0 < k * (a/4) := by positivity
  have hcst : 0 ≤ (a/4/t + cost κ B (d*C) + M) / (k * (a/4)) := by positivity
  suffices hh : ∀ z, PeriodicTest z → Transverse i z →
      pairing f z ≤ (a/4/t + cost κ B (d*C) + M) / (k * (a/4)) * moment q z by
    obtain ⟨hi,hb'⟩ := dual hpq hcst hf.transverse hf.measurable hf.periodic hf.integrable hh
    exact ⟨hi,(moment_eq hpq.pos hi).symm.le.trans hb'⟩
  intro z hz hz'
  have hr' := probe hu hC he hk hd hf heq h0 ha ht hc hpq hσ hz hz'
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  have H := (le_div_iff₀' ht').mpr hr'
  rw [mul_div_right_comm] at H
  linarith only [H]

/-- A single second-order exponent is enough to force the same exponent
on the shear speed. The first-order bounds may be supplied separately. -/
theorem Profile.mem_of_second (hf : Profile i f) (hT : 0 < T) (ha : 0 < a)
    (hr : W1Reference r T c B C) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (h : CompactFluxEquation κ (shear i e f) r e σ T)
    (h0 : r 0 =ᵐ[torusVolume d] datum i a) (hp : 1 < p) (hM : 0 ≤ M)
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 T), TorusSobolevAt (r s) (ENNReal.ofReal p) M) :
    MemLp f (ENNReal.ofReal p) (torusVolume d) := by
  obtain ⟨_,_,hh⟩ := hf.estimate hT ha hr he hk hd h h0
  have hpq := Real.HolderConjugate.conjExponent hp
  exact (hh _ _ (d * (|σ| * M)) hpq (by positivity)
    (hs.mono fun _ hs' => DiffusionTest.sobolev hpq hs' i σ)).1

/-- For the reference solution of Theorem 1 every finite exponent
is necessary on the shear. The good times need not be common in p. -/
theorem Profile.mem_of_reference (hf : Profile i f) (hT : 0 < T) (ha : 0 < a)
    (hr : TorusReference r T c) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (h : CompactFluxEquation κ (shear i e f) r e σ T)
    (h0 : r 0 =ᵐ[torusVolume d] datum i a) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp f p (torusVolume d) := by
  obtain ⟨_,hr'⟩ := SingularFlow.of_exponent hr (referenceExponent_mem d)
  rcases le_or_gt p 1 with hp' | hp'
  · exact (memLp_one_iff_integrable.mpr hf.integrable).mono_exponent hp'
  have hlarge : 1 < p.toReal := by
    simpa using ENNReal.toReal_strict_mono hp hp'
  obtain ⟨_,hM,hs⟩ := hr.spatial p.toReal hlarge.le
  simpa only [ENNReal.ofReal_toReal hp] using hf.mem_of_second hT ha hr' he hk hd h h0
    hlarge hM hs

end ShearRegularity

end JabinWang
