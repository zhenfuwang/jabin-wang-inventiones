import JabinWang.Theorem1W1Uniform

/-!
# The estimates of Theorem 1 without any second weak derivatives of the reference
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

/-- The original extended relative entropy bound on the closed interval.
Both selected densities still solve their respective equations, and the
particle law obeys (8) at every time. -/
theorem theorem1_w1 (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    ∃ v q w, ReferenceVersion r v T c ∧ W1Reference v T c B (d*C) ∧
      SpaceTimeFluxEquation κ F v e σ T ∧ ParticleVersion ρ q T ∧
      CompactEntropySolution ρ w e F f κ τ T ∧ ClosedEntropySolution q w e F f κ τ T ∧
      FirstOrder.extendedUpper q v κ f T σ τ c = FirstOrder.extendedUpper ρ r κ f T σ τ c ∧
      UniformEstimate ρ q r v κ f T σ τ c ∧
      (∀ s ∈ Icc 0 T, particleKL (torusVolume d) (q s) (v s) ≤
        FirstOrder.extendedUpper ρ r κ f T σ τ c s) ∧
      (particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ →
        ClosedTraces ρ q v T (FirstOrder.upper ρ r κ f T σ τ c)) := by
  obtain ⟨v, hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  obtain ⟨q, w, hq, hw, hcl, _, hu⟩ := hv.estimate hN (hσ.trans_le hle) hsol
  have hb (s) (hs : s ∈ Icc 0 T) : particleKL (torusVolume d) (q s) (v s) ≤
      FirstOrder.extendedUpper ρ r κ f T σ τ c s := by
    by_cases hi : particleKL (torusVolume d) (ρ 0) (r 0) = ∞
    · rw [FirstOrder.extendedUpper_infinite hi]
      exact le_top
    exact (((hu hi).2.2.initial hσ).original hle).2 s hs
  exact ⟨v, q, w, hv.toReferenceVersion, hv.regularity, hv.equation, hq, hw, hcl,
    FirstOrder.extendedUpper_congr hv.toReferenceVersion hq,
    uniformEstimate_of_bound hv.toReferenceVersion hT hN hσ hc hw.toProbabilityData
      (intrinsic hr) hb, hb, fun hi => ((hu hi).2.2.initial hσ).paper hle⟩

/-- With the quadratic error, the particle diffusivity can approach the
reference diffusivity from either side. The inviscid reference σ = 0 is
also allowed. -/
theorem theorem1_w1_quadratic (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    let G := FirstOrder.size r T
    let L := d * (G / c)
    let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
    ∃ v q w, ReferenceVersion r v T c ∧ W1Reference v T c B (d*C) ∧
      SpaceTimeFluxEquation κ F v e σ T ∧ ParticleVersion ρ q T ∧
      CompactEntropySolution ρ w e F f κ τ T ∧ ClosedEntropySolution q w e F f κ τ T ∧
      ∀ θ, 0 < θ → θ ≤ τ → ∀ s ∈ Icc 0 T,
        particleKL (torusVolume d) (q s) (v s) + 1 / N ≤
          ENNReal.ofReal (Real.exp (FirstOrder.quadraticGrowth κ θ c G * s)) *
            (H₀ + 1 / N + ENNReal.ofReal ((σ - τ) ^ 2 / (2 * τ) * L ^ 2 * s)) := by
  intro G L H₀
  obtain ⟨v, hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  obtain ⟨q, w, hq, hw, hcl, hu, _⟩ := hv.estimate hN hτ hsol
  exact ⟨v, q, w, hv.toReferenceVersion, hv.regularity, hv.equation, hq, hw, hcl, hu⟩

/-- The displayed estimate for the original space-time densities. -/
theorem theorem1_w1_inequality (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T) :
    let M := FirstOrder.coefficient ρ r f T σ τ c
    let k := kernelNorm κ
    let H₀ := particleKL (torusVolume d) (ρ 0) (r 0)
    ∀ᵐ s ∂volume.restrict (Icc 0 T), particleKL (torusVolume d) (ρ s) (r s) ≤
      ENNReal.ofReal (Real.exp (M * (k + k ^ 2) * s)) *
        (H₀ + 1 / N + ENNReal.ofReal (M * (1 + s * (1 + k ^ 2)) * |σ - τ|)) := by
  obtain ⟨v, q, _, hv, _, _, hq, _, _, _, _, hb, _⟩ :=
    theorem1_w1 hN hT hσ hle hc e hk hd hF hr heq hsol
  filter_upwards [hv.agree, hq.agree, ae_restrict_mem measurableSet_Icc] with s he he' hs
  rw [particleKL_congr he' (show r s =ᵐ[torusVolume d] v s from ae_restrict_of_ae he.symm)]
  exact hb s hs

/-- If both traces are prescribed continuously, all time sections of the
input densities satisfy the estimates, including the terminal one. -/
theorem theorem1_w1_continuous (hN : 0 < N) (hT : 0 < T) (hτ : 0 < τ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hsol : EntropySolution ρ e F f κ τ T)
    (hc' : ContinuousOn (Function.uncurry r) (Icc 0 T ×ˢ univ))
    (hρ : JointTraceContinuous ρ T) :
    QuadraticEstimate ρ ρ r r κ T σ τ c ∧
    (0 < σ → σ ≤ τ → ∀ s ∈ Icc 0 T, particleKL (torusVolume d) (ρ s) (r s) ≤
      FirstOrder.extendedUpper ρ r κ f T σ τ c s) := by
  obtain ⟨v, hv⟩ := theorem1_w1_uniform hT hc e hk hd hF hr heq
  obtain ⟨q, w, _, _, _, hb, hu⟩ := hv.estimate hN hτ hsol
  have he (hi : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞) (s) (hs : s ∈ Icc 0 T) :
      particleKL (torusVolume d) (ρ s) (r s) = particleKL (torusVolume d) (q s) (v s) := by
    have ht := (hu hi).2.2.shifted τ hτ le_rfl
    have hq := ht.eq_of_jointConvergence hs (p := ρ s)
      fun φ hφ => (hρ φ hφ s hs).tendsto.mono_left (traceFilter_le _ _)
    rw [← hv.eq_of_continuous hT hc' hv.agree hs, particleKL_congr hq (ae_eq_refl (v s))]
  constructor
  · unfold QuadraticEstimate
    intro G L H₀ θ hθ hle s hs
    by_cases hi : H₀ = ∞
    · rw [hi, top_add, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
      exact le_top
    rw [he hi s hs]
    exact hb θ hθ hle s hs
  intro hσ hle s hs
  by_cases hi : particleKL (torusVolume d) (ρ 0) (r 0) = ∞
  · rw [FirstOrder.extendedUpper_infinite hi]
    exact le_top
  rw [he hi s hs]
  exact (((hu hi).2.2.initial hσ).original hle).2 s hs

end JabinWang
