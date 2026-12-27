import JabinWang.MarginalSobolev
import JabinWang.FisherInput

/-!
# Fisher and gradient estimates from the hypotheses of Theorem 1

Every distributional gradient witness from Definition 2 can be used.
The projection result holds on every initial time interval. No separate
PDE for a marginal and no assumption on a derivative of its density are
needed.
-/

namespace JabinWang
open MeasureTheory Real Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {r : ℝ → Cell d → ℝ} {t s c M σ σN : ℝ}

theorem GradientSlab.restrict (h : GradientSlab ρ w e t) (hs : s ≤ t) : GradientSlab ρ w e s :=
  ⟨⟨h.probability.measurable, h.probability.initial,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h.probability.probability⟩,
    h.fisher.restrict hs, ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h.slices⟩

theorem SobolevSlab.prefix {P : ℝ → InteractionFields (Cell d) d}
    (h : SobolevSlab r P t c M) (hs : s ≤ t) : SobolevSlab r P s c M :=
  ⟨h.measurable, ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h.spatial,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h.lower,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs) h.mass⟩

structure MarginalGradientEstimates (ρ : ℝ → (Fin N → Cell d) → ℝ)
    (w : Fin N → ℝ × (Fin N → Cell d) → E) (e : Fin d → E) (r : ℝ → Cell d → ℝ)
    (t c : ℝ) : Prop where
  joint : GradientSlab ρ w e t
  reference : ∀ k, GradientSlab (tensorFlow k r) (tensorGradient k e r) e t
  marginal : ∀ {k} (a : Fin k ↪ Fin N),
    GradientSlab (marginalFlow (torusVolume d) a ρ) (marginalGradient (torusVolume d) a w) e t
  projection : ∀ {k} (a : Fin k ↪ Fin N) (i : Fin k), ∀ s ∈ Icc 0 t,
    marginalInformation ρ w e r s a i ≤ coordinateInformation ρ w e r s (a i)
  coordinate : ExchangeableOn ρ t → ∀ {k} (a : Fin k ↪ Fin N) (i : Fin k), ∀ s ∈ Icc 0 t,
    marginalInformation ρ w e r s a i ≤ fisherIntegral ρ w e r s
  information : ExchangeableOn ρ t → ∀ {k}, 0 < k → ∀ a : Fin k ↪ Fin N, ∀ s ∈ Icc 0 t,
    fisherIntegral (marginalFlow (torusVolume d) a ρ) (marginalGradient (torusVolume d) a w)
      e r s ≤ fisherIntegral ρ w e r s
  derivative : ExchangeableOn ρ t → ∀ {k B I}, 0 ≤ B →
    essentialMarginalError k ρ r t ≤ ENNReal.ofReal B → fisherIntegral ρ w e r t ≤ I →
    marginalDerivativeError k w e r t ≤
      ENNReal.ofReal (√t * √I + t * B * (d * (FirstOrder.size r t / c)))
  sobolev : ExchangeableOn ρ t → ∀ {k B I}, 0 ≤ B →
    essentialMarginalError k ρ r t ≤ ENNReal.ofReal B → fisherIntegral ρ w e r t ≤ I →
    marginalSobolevError k ρ w e r t ≤
      ENNReal.ofReal (t * B + k * (√t * √I + t * B * (d * (FirstOrder.size r t / c))))

theorem GradientSlab.marginal_estimates {v : ℝ → Cell d → ℝ}
    (e : OrthonormalBasis (Fin d) ℝ E) (h : GradientSlab ρ w e t) (ht : 0 ≤ t) (hc : 0 < c)
    (hs : ScoreSlab r t c (FirstOrder.size r t)) (hv : ReferenceVersion r v t c) :
    MarginalGradientEstimates ρ w e r t c := by
  haveI := FiniteDimensional.of_fintype_basis e.toBasis
  haveI := FiniteDimensional.complete ℝ E
  refine ⟨h, hs.tensor e.orthonormal hc ht hv, fun a => h.project a, ?_, ?_, ?_, ?_, ?_⟩
  · intro k a i s hst
    exact (h.restrict hst.2).information_project_of_score e.orthonormal hc (hs.prefix hst.2) a i
  · intro hex k a i s hst
    have ha' : ExchangeableOn ρ s :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hst.2) hex
    exact (h.restrict hst.2).marginalInformation_le_of_score e ha' hc (hs.prefix hst.2) a i
  · intro hex k hpos a s hst
    have ha' : ExchangeableOn ρ s :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hst.2) hex
    exact (h.restrict hst.2).marginalFisher_le_of_score e ha' hc (hs.prefix hst.2) hpos a
  · intro hex k B I
    exact h.marginalDerivativeError_le_of_score e hex hc ht hs hv
  · intro hex k B I
    exact h.marginalSobolevError_le_of_score e hex hc ht hs hv

theorem theorem1_marginal_fisher {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
    {P : Set ℝ} (hN : 0 < N) (ht : 0 < t) (hσN : 0 < σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c P) (hp : referenceExponent d ∈ P)
    (heq : CompactFluxEquation κ F r e σ t)
    (hsol : CompactEntropySolution ρ w e F f κ σN t)
    (h0 : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞) : MarginalGradientEstimates ρ w e r t c := by
  obtain ⟨v, hv⟩ := theorem1_quadratic_uniform ht hc e hk hd hF hr hp heq
  have hv' := hv.toReferenceVersion
  have ha := (hv'.initial_kl ht.le hN hsol.toProbabilityData).1.mp h0
  have h := hsol.gradientSlab ht hσN e hk hd hF ha
  obtain ⟨M, hM, hs⟩ := hr.canonical_slab hp ht e.orthonormal hk hd hF heq
  exact h.marginal_estimates e ht.le hc (hs.score hM) hv'

end JabinWang
