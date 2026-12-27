import JabinWang.MaterialComparison

/-!
# The integrated logarithmic identity with compact time tests

Choose all representatives on the full interval. The material weak
steps are obtained locally. Control of the limiting action uses
the full Fisher integral and the finite spatial Hessian power.
-/

namespace JabinWang
open MeasureTheory Set FirstOrder
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {t σ σN c : ℝ} {S : Set ℝ}

theorem InteriorEntropySolution.log_identity (ht : 0 < t) (hσN : 0 < σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (href : TorusReference r t c S) (hexp : referenceExponent d ∈ S)
    (hflux : InteriorFluxEquation κ F r e σ t)
    (hsol : InteriorEntropySolution ρ w e F f κ σN t) :
    let W := kernelMatrix hκ hκ'
    let U := kernelVector hκ hκ'
    let P := kernelFields W U (canonicalGrad r) (canonicalHess r)
    let a := splitSource W U F f r P e σ
    let R := singularReference F f (divergenceSize f) W U r a P e
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    ∃ M v Q, SobolevReference r v P Q R t c M ∧
      let g := materialLogRate v (densityScore ρ w) e Q R σN
      Integrable g (particleLaw m ρ t) ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 t), logPairing m (ρ s) (productDensity N (v s)) -
        logPairing m (ρ 0) (productDensity N (v 0)) = ∫ z, g z ∂particleLaw m ρ s := by
  intro W U P a R m
  obtain ⟨M, v, Q, hv, hc'⟩ := hsol.material_fields ht hσN hc e hκ hκ' hF href hexp hflux
  have hK := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (kernelNorm_nonneg κ)
  have htr := hv.traceReference hc
  refine ⟨M, v, Q, hv, hc'.logarithm, ?_⟩
  filter_upwards [hc'.steps, ae_restrict_mem measurableSet_Icc] with s hstep hst
  obtain ⟨T, hT⟩ := hstep
  have hi : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hst.2
  exact hT.material_pairing e.orthonormal hK (fun _ hq =>
    ⟨htr.pos (hi hq), htr.measurable (hi hq), (htr.density _ (hi hq)).2⟩)
    (fun _ hu => hc'.bounds _ (hi hu))

end JabinWang
