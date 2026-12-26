import JabinWang.Theorem1Sobolev
import JabinWang.SingularEntropySolution
import JabinWang.EntropyRescale

/-!
# Theorem 1 with the negative Sobolev norm of the interaction

The proof constructs the two representatives, establishes the distributional
kernel pairings and applies the entropy estimate on the entire time interval.
The constant absorbs the cost of choosing bounded potentials.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {κ : KernelDistribution d} {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t σ σN E₀ D c M A : ℝ}

/-- All times, including the terminal trace. The initial entropy uses
the original densities. The kernel enters only through the sum of the
two negative Sobolev norms from Definition 1. -/
def Theorem1Conclusion (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E)
    (P : ℝ → InteractionFields (Cell d) d) (R : ReferenceEquation (Cell d) E)
    (κ : KernelDistribution d) (t σ σN E₀ D c M A : ℝ) : Prop :=
  ∃ v Q q, SobolevReference r v P Q R t c M ∧ SlabEquation v Q R e σ t ∧
    JointLimit ρ q t ∧ JointLiouvilleEquation q (configurationDrift ρ r P e w R) σN t ∧
    JointTraceContinuous q t ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
    LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (v s)) (Icc 0 t) ∧
    ∀ s ∈ Icc 0 t, Integrable (fun x => q s x * Real.log (q s x / productDensity N (v s) x))
      (Measure.pi fun _ => torusVolume d) ∧ particleEntropy (torusVolume d) (q s) (v s) ≤
        entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
          (16 * theorem1Constant d σ E₀ D c (sobolevGradientBound d M) ((d * d : ℕ) * A))
          (kernelNorm κ) σ σN s

/-- The estimate for any split satisfying the quantitative conclusion
of the kernel decomposition. This form also applies to unbounded drifts
when their transport and weighted integrability properties are available. -/
theorem theorem1_kernel
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (he : Orthonormal ℝ e)
    (hk : KernelSplit κ W U (4 * kernelNorm κ))
    (hW : ∀ q, (P q).V = translatedMatrix W)
    (hU : ∀ q, (P q).U = fun j x y => U j (x - y))
    (href : SobolevSlab r P t c M) (hi : LocallyIntegrable (r 0) volume)
    (hH : HessianSlope P t A)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : SingularEntropySolution ρ r w e P R σN t)
    (htime : ReferenceTimeEquation r R.dt t) (heq : SlicedEquation r P R e σ t)
    (hd : ∀ᵐ q ∂volume.restrict (Icc 0 t), R.divMean q = meanDivergence U P q)
    (hvel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ∀ i, MemLp (R.lift i) 2 (particleLaw (Measure.pi fun _ => torusVolume d) ρ s)) :
    Theorem1Conclusion ρ r w e P R κ t σ σN E₀ D c M A := by
  obtain ⟨Q, hq, hb⟩ := href.boundedFields hM hA hH (hk.bounds href hW hU)
  obtain ⟨v, hv, heq'⟩ := href.ofEquation ht hM hq htime hi heq
  have hs := (hsol.onTests he).changeReference hv.agree hq.vector hq.matrix
  have ha : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ v (densityScore ρ w) e Q R s
        (empiricalDivergence ρ (densityScore ρ w) e P s) := by
    filter_upwards [hsol.gradient, hvel, ae_restrict_mem measurableSet_Icc] with s hg hvs hst
    obtain ⟨hu, hw⟩ := hg.score hsol.measurable hsol.nonneg
    exact hv.kernelActions ht hst hc hM he heq' hk hW hU hd heq.divF hdiv
      hsol.measurable hsol.nonneg hsol.mass hu hw hvs
  have hK := kernelNorm_nonneg κ
  have hA' : 0 ≤ ((d * d : ℕ) : ℝ) * A := by positivity
  obtain ⟨q, hl, hw, htq, hinit, hagree, hlsc, hu⟩ :=
    theorem1_slab hN ht hσ hσN (mul_nonneg (by norm_num) hK) hE hD hc hA' he
      hv.density h₀ hb hdiv hs hsol.joint hv.slab hv.equation heq' ha
  rw [particleEntropy_congr_reference (ρ 0) hv.initial] at hu
  refine ⟨v, Q, q, hv, heq', hl, hw, htq, hinit, hagree, hlsc, fun s hst => ⟨(hu s hst).1, ?_⟩⟩
  have hpos := particleEntropy_nonneg (hl.nonneg s) (hl.mass s hst)
    (fun x => hc.trans_le ((hv.density s hst).1 x)) (hv.density s hst).2 (hu s hst).1
  exact (hu s hst).2.trans (entropyUpperBound_rescale (theorem1Constant_nonneg hσ hE hD)
    hK hst.1 (hpos.trans (hu s hst).2))

end JabinWang
