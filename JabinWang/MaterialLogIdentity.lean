import JabinWang.LocalMaterial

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
  obtain ⟨hr, A, hA⟩ := href.data hexp
  have heq := hflux.extend ht.le le_rfl hr hκ hκ' e.orthonormal hF
  have hk : KernelSplit κ W U (4 * kernelNorm κ) := kernelSplit_chosen hκ hκ'
  have he := e.orthonormal
  have hspan (v : E) : v = ∑ j, ⟪v, e j⟫ • e j := by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm
  let D := divergenceSize f
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hfield := hF.distributional.externalField
  obtain ⟨M, hM, hs⟩ := hr.slab ht.le heq W U
  have hg := canonicalGrad_measurable hr.measurable
  have hh := canonicalHess_measurable hr.measurable
  have hi := integrable_of_integral_eq_one hr.initial
  have htime := ((torusFlux_iff_referenceTime ht.le hk hs he hF hr.periodic hi).mp heq).split
    ht.le hk hs
  have ha : Measurable (Function.uncurry a) :=
    hk.measurable_source hfield hr.measurable hg hh
  have htest := hsol.externalTests
  have hp := hk.bounds hs (fun _ => rfl) (fun _ => rfl)
  have hG : 0 ≤ size r t := firstOrderSize_nonneg _ _ _
  obtain ⟨Q, hq⟩ := representatives hs hM hg hG (hs.firstOrderSize_bound hM)
  have hdata := hq.toSobolevFields
  have hpde : SlabEquation r Q (materialEquation Q e R) e σ t :=
    JabinWang.material_slab hs hM hdata hk he hfield hD ha hg hh
      (ae_of_all _ fun _ => ae_of_all _ fun _ => sub_add_cancel _ _)
  obtain ⟨b, henv⟩ := hk.driftEnvelope (a := a) he hspan hfield hs hM
    hsol.measurable hsol.nonneg hsol.mass hF.distributional.tests htest
  have hd : StronglyMeasurable (Function.uncurry R.drift) :=
    hk.drift_measurable hfield hr.measurable hg
  have hdt := henv.time_integrable ha hd he hdata hM hpde
  obtain ⟨v, hv⟩ := hs.withFields (R := R) ht hM hdata htime ha
    (periodic_locallyIntegrable hr.periodic hi) hdt
  have heq' := material_slab_congr hpde hr.measurable hv.slab.measurable hv.agree
  have hshort := hsol.distributional_before hc e hκ hκ' hF href hexp hflux
  have htests (s) (hs : s ∈ Ioo 0 t) := ((hshort s hs).onTests he).changeReference
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2.le) hv.agree)
    hq.vector hq.matrix
  have hf : Measurable (Function.uncurry R.divF) :=
    (measurable_const.max (measurable_const.min hfield.div_measurable)).comp measurable_snd
  have hdiv : ∀ q ∈ Icc 0 t, ∀ x, |R.divF q x| ≤ D := fun _ _ => boundedDiv_bound f hD
  have hfi := hsol.fisher_closed ht hσN he hk
    (mul_nonneg (by norm_num) (kernelNorm_nonneg κ)) hF
  have hkernel (s) (hst : s ∈ Icc 0 t) :
      KernelActions (torusVolume d) ρ v (densityScore ρ w) e Q (materialEquation Q e R) s
        (empiricalDivergence ρ (densityScore ρ w) e P s) := by
    have hgrad := (hfi.restrict hst.2).gradient hst hsol.measurable hsol.nonneg hsol.mass
      he hsol.gradient
    obtain ⟨hu, hw⟩ := hgrad.score hsol.measurable hsol.nonneg
    exact hv.kernelActions_of_integrable ht hst hc he hdt (materialEquation Q e R).dt 0 hk
      (fun _ => rfl) (fun _ => rfl) (ae_of_all _ fun _ => rfl) hf hdiv
      hsol.measurable hsol.nonneg hsol.mass hu hw (fun _ => MemLp.zero')
  have hscore := jointScore_particleSlice hsol.measurable hsol.nonneg
    (fisherGradient_of_joint hsol.measurable hsol.nonneg hsol.mass he hsol.fisher hsol.gradient)
    hsol.gradient
  have hK := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (kernelNorm_nonneg κ)
  have htr := hv.traceReference hc
  have hsteps := local_material_steps ht hσN hD htr he (hq.bounds hp) (hq.power hA)
    hscore hdiv htests hv.slab hv.equation heq'
    ((ae_restrict_mem measurableSet_Icc).mono hkernel) hd hdt henv
  refine ⟨M, v, Q, hv, hsol.testing.integrable_log_rate ht.le he hfi hK htr hv.slab
    (hq.power hA) (hq.bounds hp) heq' hd (hkernel t (right_mem_Icc.mpr ht.le)), ?_⟩
  filter_upwards [hsteps, ae_restrict_mem measurableSet_Icc] with s hstep hst
  obtain ⟨T, hT⟩ := hstep
  have hi : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hst.2
  exact hT.material_pairing he hK (fun _ hq =>
    ⟨htr.pos (hi hq), htr.measurable (hi hq), (htr.density _ (hi hq)).2⟩)
    (fun _ hu => hq.bounds hp _ (hi hu))

end JabinWang
