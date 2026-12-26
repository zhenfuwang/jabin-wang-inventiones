import JabinWang.Theorem1Particle

/-!
# Theorem 1 on prescribed continuous representatives

If continuous traces are already given, the entropy bound applies at
every time to those laws. Neither entropy continuity nor an entropy
inequality at the terminal time is required.
-/

namespace JabinWang
open MeasureTheory Set

variable {N d : ℕ} {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ}
  {κ : KernelDistribution d} {f : Cell d → ℝ} {t σ σN c : ℝ}

/-- The selected joint law agrees with a weakly continuous density at
every time, including both endpoints. -/
theorem JointLimit.eq_of_continuous {q : ℝ → (Fin N → Cell d) → ℝ}
    (h : JointLimit ρ q t) (ht : 0 < t)
    (hm : Measurable (Function.uncurry ρ)) (hp : ∀ s x, 0 ≤ ρ s x)
    (hmass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi fun _ => torusVolume d) = 1)
    (hcont : JointTraceContinuous ρ t)
    (ha : ∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) :
    ∀ s ∈ Icc 0 t, q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s := by
  intro s hs
  refine eq_of_joint_tests ⟨h.measurable.of_uncurry_left, h.nonneg s, h.mass s hs⟩
    ⟨hm.of_uncurry_left, hp s, hmass s hs⟩ ?_
  intro φ hφ
  refine Measure.eqOn_Icc_of_ae_eq volume ht.ne ?_ (h.jointTraceContinuous ht φ hφ)
    (hcont φ hφ) hs
  filter_upwards [ha] with u hu
  exact integral_congr_ae (hu.mul (ae_eq_refl φ))

/-- A given continuous reference agrees pointwise with the selected one. -/
theorem FirstOrder.Estimate.continuous_reference (h : FirstOrder.Estimate ρ r κ f t σ σN c)
    (ht : 0 < t) (hr : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ)) :
    ∃ q, JointLimit ρ q t ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 t), q s =ᵐ[Measure.pi (fun _ => torusVolume d)] ρ s) ∧
      ∀ s ∈ Icc 0 t, Integrable (fun x => q s x * Real.log (q s x / productDensity N (r s) x))
          (Measure.pi fun _ => torusVolume d) ∧
        particleEntropy (torusVolume d) (q s) (r s) ≤ FirstOrder.upper ρ r κ f t σ σN c s := by
  obtain ⟨_, v, q, hv, hq, _, _, ha, _, hb⟩ := h
  have he : ∀ᵐ s ∂volume.restrict (Icc 0 t), v s = r s := by
    filter_upwards [ha, ae_restrict_mem measurableSet_Icc] with s hs hst
    have hv' : Continuous (v s) :=
      hv.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hst, trivial⟩)
    have hr' : Continuous (r s) :=
      hr.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hst, trivial⟩)
    exact (Continuous.ae_eq_iff_eq volume hv' hr').mp hs.1
  refine ⟨q, hq, ha.mono (fun _ hs => hs.2), fun s hs => ?_⟩
  have hvs : v s = r s := by
    funext x
    have hvc : ContinuousOn (fun u => v u x) (Icc 0 t) :=
      hv.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hu, trivial⟩)
    have hrc : ContinuousOn (fun u => r u x) (Icc 0 t) :=
      hr.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hu => ⟨hu, trivial⟩)
    exact Measure.eqOn_Icc_of_ae_eq volume ht.ne
      (he.mono fun _ hu => congrFun hu x) hvc hrc hs
  rw [← hvs]
  exact (hb s hs).2.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {F : Cell d → E}

/-- The pointwise entropy estimate for solutions with prescribed traces. -/
theorem theorem1_continuous
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (hr : TorusReference r t c)
    (heq : SpaceTimeFluxEquation κ F r e σ t)
    (hsol : SpaceTimeEntropySolution ρ w e F f κ σN t)
    (hrc : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (hρc : JointTraceContinuous ρ t) :
    ∀ s ∈ Icc 0 t, Integrable (fun x => ρ s x * Real.log (ρ s x / productDensity N (r s) x))
        (Measure.pi fun _ => torusVolume d) ∧
      particleEntropy (torusVolume d) (ρ s) (r s) ≤ FirstOrder.upper ρ r κ f t σ σN c s := by
  have h := theorem1 hN ht hσ hσN hc e hκ hκ' hF hr heq hsol
  obtain ⟨q, hq, ha, hb⟩ := h.continuous_reference ht hrc
  intro s hs
  have he := hq.eq_of_continuous ht hsol.measurable hsol.nonneg hsol.mass hρc ha s hs
  have hg : (fun x => q s x * Real.log (q s x / productDensity N (r s) x))
      =ᵐ[Measure.pi fun _ => torusVolume d]
        (fun x => ρ s x * Real.log (ρ s x / productDensity N (r s) x)) := by
    filter_upwards [he] with x hx
    rw [hx]
  refine ⟨(hb s hs).1.congr hg, le_trans (le_of_eq ?_) (hb s hs).2⟩
  exact congrArg (· / (N : ℝ)) (integral_congr_ae hg.symm)

end JabinWang
