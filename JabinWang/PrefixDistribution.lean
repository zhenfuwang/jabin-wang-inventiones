import JabinWang.QuadraticTraces
import JabinWang.EndpointSolution

/-!
# The centered particle equation on all shorter intervals

The kernel decomposition, canonical derivatives and split source are
fixed before choosing the shorter interval. The external tests up to
almost every time therefore use one common reference velocity.
-/

namespace JabinWang
open MeasureTheory Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ} {S : Set ℝ}

theorem InteriorEntropySolution.distributional_before (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c S) (hp : referenceExponent d ∈ S)
    (heq : InteriorFluxEquation κ F r e σ t)
    (h : InteriorEntropySolution ρ w e F f κ σN t) :
    let W := kernelMatrix hk hd
    let U := kernelVector hk hd
    let P := kernelFields W U (canonicalGrad r) (canonicalHess r)
    let a := splitSource W U F f r P e σ
    let R := singularReference F f (divergenceSize f) W U r a P e
    ∀ u ∈ Ioo 0 t, DistributionalEntropySolution ρ r w e P R σN u := by
  intro W U P a R u hu
  have hsplit := kernelSplit_chosen hk hd
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hs := h.restrict hu.1.le hu.2 e.orthonormal hn hsplit hF.measurable
  have htested := hs.tested hu.1.le e.orthonormal hn hk hd hF.measurable
  have hw := (kernelEntropySolution_iff hu.1.le e.orthonormal hsplit).mp htested
  have hdata := ((hr.restrict hu.2.le).data hp).1
  exact hw.centered hu.1 hc e.orthonormal hn hsplit hF hdata
    (heq.extend hu.1.le hu.2.le (hr.data hp).1 hk hd e.orthonormal hF)

theorem InteriorEntropySolution.externalTests {e : Fin d → E}
    (h : InteriorEntropySolution ρ w e F f κ σN t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : Fin N,
      ExternalTests (particleLaw (Measure.pi fun _ => torusVolume d) ρ s) (fun z => z.2 i) F e :=
  ae_Icc_of_interior fun _ hu => (h.current.restrict hu.1.le hu.2).tests h.measurable h.nonneg

end JabinWang
