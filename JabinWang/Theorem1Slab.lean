import JabinWang.JointLiouville
import JabinWang.JointUniqueness
import JabinWang.RepresentativeBound
import JabinWang.ReferenceExtension
import JabinWang.LogReference
import JabinWang.SlabEquation
import JabinWang.RestrictedLogTests

/-!
# Theorem 1 with finite-interval data and distributional time equations

The conclusion selects a measurable representative of the joint density
and proves the rescaled entropy estimate for all its traces. The kernel
actions and regularity of the reference solution on the slab are explicit
inputs.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {u : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {P : ℝ → InteractionFields (Cell d) d} {R : ReferenceEquation (Cell d) E}
  {δ : ℝ → ℝ} {t σ σN K E₀ D c G A : ℝ}
  {drift : ((Fin N → Cell d) → ℝ) → ℝ → ℝ}

/-- The bound on a nondegenerate closed time interval. The reference
extension and the continuous representative are constructed in the proof. -/
theorem theorem1_slab
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hK : 0 ≤ K)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hA : 0 ≤ A) (he : Orthonormal ℝ e)
    (href : ∀ s ∈ Icc 0 t, (∀ x, c ≤ r s x) ∧ (∫ x, r s x ∂torusVolume d) = 1)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hP : ∀ s ∈ Icc 0 t, (P s).Bounds (torusVolume d) K G A)
    (hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D)
    (hsol : EntropySolutionOnTests (torusVolume d) ρ u σN t (torusTests N e)
      (particleDrift (torusVolume d) ρ r P e u R (torusTests N e)) R.divF δ)
    (hjoint : JointLiouvilleEquation ρ drift σN t)
    (hslab : ReferenceSlab r P R t) (htime : ReferenceTimeEquation r R.dt t)
    (heq : SlabEquation r P R e σ t)
    (hkernel : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      KernelActions (torusVolume d) ρ r u e P R s (δ s)) :
    ∃ q, JointLimit ρ q t ∧ JointLiouvilleEquation q drift σN t ∧
      JointTraceContinuous q t ∧ q 0 =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ 0 ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
      LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (q s) (r s)) (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, Integrable (fun x => q s x * Real.log (q s x / productDensity N (r s) x))
        (Measure.pi fun _ => torusVolume d) ∧ particleEntropy (torusVolume d) (q s) (r s) ≤
          entropyUpperBound N (particleEntropy (torusVolume d) (ρ 0) (r 0))
            (theorem1Constant d σ E₀ D c G A) K σ σN s := by
  have hr (s : ℝ) (hs : s ∈ Icc 0 t) (x : Cell d) := hc.trans_le ((href s hs).1 x)
  have hdata := heq.data hr hkernel
  obtain ⟨B, hB⟩ := heq.timeGrowth
  obtain ⟨r', P', R', hreg, hr', hP', hd⟩ := hslab.extend ht hc
    (fun s hs => (href s hs).1) (fun s hs => (hP s hs).gradient_bound)
    hA (fun s hs => (hP s hs).growth) hB htime
  have hae := theorem1_torus_extension_ae hN ht.le hσ hσN hK hE hD hc hA he
    (fun s hs => ⟨(href s hs).1, hslab.measurable.of_uncurry_left, (href s hs).2⟩)
    h₀ hP hdiv hsol (hreg.log he) hr' hP' hd hslab.measurable hdata
  have hent := hsol.uniformParticleEntropy hσ hσN hD he (fun s hs => (hP s hs).firstOrder) hdiv hdata
  have hw := hjoint.balance ht hsol.measurable hsol.nonneg hsol.mass
  have hlog : ContinuousOn (fun z : ℝ × Cell d => Real.log (r z.1 z.2)) (Icc 0 t ×ˢ univ) :=
    hslab.continuous.log (fun z hz => (hr z.1 hz.1 z.2).ne')
  obtain ⟨M, hM⟩ := hreg.log_bounded
  have hb (s) (hs : s ∈ Icc 0 t) (x : Cell d) : ‖Real.log (r s x)‖ ≤ M := by
    rw [← hr' hs]
    exact hM (s, x)
  obtain ⟨q, hq, hinit, hagree, hlsc, hbound⟩ :=
    hw.representative_bound hN ht hsol.measurable hsol.nonneg hsol.mass hent
      (fun s hs => ⟨hr s hs, hslab.measurable.of_uncurry_left, (href s hs).2⟩)
      hlog ⟨M, hb⟩ (by unfold entropyUpperBound; fun_prop) hae
  exact ⟨q, hq, hjoint.congr ht.le hinit hagree, hq.jointTraceContinuous ht,
    hinit, hagree, hlsc, hbound⟩

end JabinWang
