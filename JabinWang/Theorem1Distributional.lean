import JabinWang.Theorem1Divergence
import JabinWang.ReferenceSource
import JabinWang.RegularCurrent

/-!
# Theorem 1 with a distributional divergence and a tested particle current

The only external norm in the estimate is the bound on the divergence.
The weak equations use finite Lebesgue pairings. The regular part of
the particle current acts on smooth tests with a time cutoff.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Definition 2 in the centered formulation. Require the regular
current in the distributional equation to act by genuine integrals.
Lean's value for an integral outside its domain would otherwise be zero. -/
structure DistributionalEntropySolution (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (r : ℝ → Cell d → ℝ) (w : Fin N → ℝ × (Fin N → Cell d) → E)
    (e : Fin d → E) (P : ℝ → InteractionFields (Cell d) d)
    (R : ReferenceEquation (Cell d) E) (σN t : ℝ) : Prop
    extends SingularEntropySolution ρ r w e P R σN t where
  current : TestedCurrent ρ R e t

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {r a : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {P : ℝ → InteractionFields (Cell d) d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t σ σN E₀ D c M A K : ℝ}

/-- Isolate a particle by testing the full configuration and subtract
the bounded mean velocity. Each original test may have its own exceptional
set in time. Two trigonometric tests per coordinate suffice. -/
theorem DistributionalEntropySolution.externalTests
    (h : DistributionalEntropySolution ρ r w e P (singularReference F f D W U r a P e) σN t)
    (hk : KernelSplit κ W U K) (he : Orthonormal ℝ e) (hF : ExternalField F f e D)
    (hr : SobolevSlab r P t c M) (hM : 0 ≤ M)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => (P z.1).grad j z.2)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N,
      ExternalTests (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) (fun z => z.2 i) F e := by
  have hm : StronglyMeasurable (Function.uncurry (meanVelocity W U r P e)) := by
    have hd := hk.drift_measurable (a := a) hF hr.measurable hg
    have hu := hd.sub (hF.measurable.comp_measurable (measurable_snd (α := ℝ)))
    simpa only [Function.uncurry, singularReference, Pi.sub_def, Function.comp_def,
      add_sub_cancel_left] using hu
  obtain ⟨C, hb⟩ := hk.bounded_mean he hr hM
  have hf : FiniteExternalActions ρ F e t :=
    finiteExternalActions_of_regular (h.current.actions h.measurable h.nonneg)
      (fun _ _ => rfl) hm ⟨C, hb.mono fun _ hq x => (hq x).1⟩ fun s hs =>
        particleLaw_finite h.measurable h.nonneg
          (fun q hq => h.mass q (Icc_subset_Icc_right hs.2 hq))
  exact ae_all_iff.mpr fun i => externalTests_of_ae
    ((measurable_pi_apply i).comp measurable_snd) (hf.coordinate i)

/-- Theorem 1 on a positive time interval, with the finite Hessian
slope in the paper's constant. The reference equation is imposed on
product tests. The ordinary time derivative, its local integrability,
and the estimates on particle marginals are obtained in the proof. -/
theorem theorem1_divergence
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN)
    (hE : 0 ≤ E₀) (hD : 0 ≤ D) (hc : 0 < c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : DistributionalDivergence F f e D)
    (h₀ : logPairing (Measure.pi fun _ => torusVolume d) (ρ 0) (ρ 0) ≤ N * E₀)
    (hi : LocallyIntegrable (r 0) volume)
    (g : ℝ → Fin d → Cell d → ℝ) (H : ℝ → Fin (d * d) → Cell d → ℝ)
    (hg : ∀ j, Measurable (fun z : ℝ × Cell d => g z.1 j z.2))
    (hh : ∀ k, Measurable (fun z : ℝ × Cell d => H z.1 k z.2)) :
    let W := kernelMatrix hκ hκ'
    let U := kernelVector hκ hκ'
    let P := kernelFields W U g H
    let a := splitSource W U F f r P e σ
    let R := singularReference F f D W U r a P e
    SobolevSlab r P t c M → HessianSlope P t A →
    ReferenceTimeEquation r (referenceSource κ F f r P e σ) t →
    DistributionalEntropySolution ρ r w e P R σN t →
    Theorem1MaterialConclusion ρ r w e P R κ t σ σN E₀ D c (referenceSize r P t A) A := by
  intro W U P a R hr hH heq hsol
  have hk : KernelSplit κ W U (4 * kernelNorm κ) := kernelSplit_chosen hκ hκ'
  have hspan (v : E) : v = ∑ j, ⟪v, e j⟫ • e j := by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm
  have ha : Measurable (Function.uncurry a) :=
    hk.measurable_source hF.externalField hr.measurable hg hh
  have htest := hsol.externalTests hk e.orthonormal hF.externalField hr hM hg
  refine theorem1_of_external_tests hN ht hσ hσN hE hD hc hM hA e.orthonormal hκ hκ'
    hF.externalField hspan hF.tests htest h₀ hi ha (heq.split ht.le hk hr)
    g H hg hh hr hH ?_ hsol.toSingularEntropySolution
  filter_upwards [hk.source_eq (F := F) (f := f) (e := e) (σ := σ) hr] with q hq
  filter_upwards with x
  dsimp only [a]
  rw [hq]
  exact sub_add_cancel _ _

end JabinWang
