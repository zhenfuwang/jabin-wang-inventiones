import JabinWang.SobolevBounds
import JabinWang.SobolevReference
import JabinWang.ReferenceCongruence
import JabinWang.Theorem1Slab

/-!
# Theorem 1 with spatial Sobolev data

Both the continuous reference solution and the weakly continuous particle
law are selected in the proof. The initial entropy on the right uses the
original initial data. The Hessian slope, transport bound and distributional
kernel inputs remain explicit.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t σ σN K E₀ D c M A : ℝ}
  {drift : ((Fin N → Cell d) → ℝ) → ℝ → ℝ}

theorem particleEntropy_congr_reference {f g : Cell d → ℝ}
    (p : (Fin N → Cell d) → ℝ) (he : f =ᵐ[volume] g) :
    particleEntropy (torusVolume d) p f = particleEntropy (torusVolume d) p g := by
  have h (i : Fin N) : ∀ᵐ x ∂Measure.pi (fun _ : Fin N => torusVolume d), f (x i) = g (x i) :=
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae
      (show f =ᵐ[torusVolume d] g from ae_restrict_of_ae he)
  unfold particleEntropy normalizedRelativeEntropy
  refine congrArg (· / (N : ℝ)) (integral_congr_ae ?_)
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp only [productDensity, hx]

/-- The finite-interval estimate from periodic Sobolev slices and the two
weak time equations. No representative or pointwise bound for the spatial
gradient is required as input. -/
theorem theorem1_sobolev
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (he : Orthonormal ℝ e)
    (href : SobolevSlab r P t c M) (hi : LocallyIntegrable (r 0) volume)
    (hH : HessianSlope P t A) (hP : PotentialBounds P t K)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hjoint : JointLiouvilleEquation ρ drift σN t)
    (htime : ReferenceTimeEquation r R.dt t) (heq : SlicedEquation r P R e σ t)
    (hkernel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ r u e P R s (δ s)) :
    ∃ v Q q, SobolevReference r v P Q R t c M ∧ SlabEquation v Q R e σ t ∧
      JointLimit ρ q t ∧ JointLiouvilleEquation q drift σN t ∧
      JointTraceContinuous q t ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
      LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (v s)) (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, Integrable (fun x => q s x * Real.log (q s x / productDensity N (v s) x))
        (Measure.pi fun _ => torusVolume d) ∧ particleEntropy (torusVolume d) (q s) (v s) ≤
          entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
            (theorem1Constant d σ E₀ D c (sobolevGradientBound d M) ((d * d : ℕ) * A))
            K σ σN s := by
  obtain ⟨Q, hq, hb⟩ := href.boundedFields hM hA hH hP
  obtain ⟨v, hv, heq'⟩ := href.ofEquation ht hM hq htime hi heq
  have hs := hsol.changeReference hv.agree hq.vector hq.matrix
  have hk : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ v u e Q R s (δ s) := by
    filter_upwards [hkernel, ae_restrict_mem measurableSet_Icc] with s hks hst
    exact hks.changeReference hst hv.agree hq.vector hq.matrix
  have hA' : 0 ≤ ((d * d : ℕ) : ℝ) * A := by positivity
  obtain ⟨q, hl, hw, htq, hinit, hagree, hlsc, hu⟩ :=
    theorem1_slab hN ht hσ hσN hK hE hD hc hA' he hv.density h₀ hb hdiv hs
      hjoint hv.slab hv.equation heq' hk
  rw [particleEntropy_congr_reference (ρ 0) hv.initial] at hu
  exact ⟨v, Q, q, hv, heq', hl, hw, htq, hinit, hagree, hlsc, hu⟩

end JabinWang
