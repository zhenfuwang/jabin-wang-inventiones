import JabinWang.Theorem1Closed

/-!
# The real integral in Theorem 1

The finiteness of (11) initially is necessary and sufficient for
the real integral estimate on the closed interval. All integrability
statements below are conclusions except at time zero. If the initial
integral diverges, use the extended estimate in `theorem1_closed`.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {σ σN t c : ℝ}

/-- Finiteness of the initial integral as written in (11), even if the
input reference agrees with its positive trace only almost everywhere. -/
theorem ReferenceVersion.initial_integral (hv : ReferenceVersion r v t c)
    (hN : 0 < N) (ht : 0 ≤ t) (hp : ProbabilityData ρ t) :
    particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞ ↔
      Integrable (fun x => ρ 0 x * Real.log (ρ 0 x / ∏ i, r 0 (x i)))
        (Measure.pi fun _ => torusVolume d) := by
  have he : v 0 =ᵐ[torusVolume d] r 0 := ae_restrict_of_ae hv.initial
  have hpos : ∀ᵐ x ∂torusVolume d, 0 < r 0 x :=
    he.mono fun x hx => (hv.pos (left_mem_Icc.mpr ht) x).trans_eq hx
  have hm : ∫ x, r 0 x ∂torusVolume d = 1 :=
    (integral_congr_ae he.symm).trans (hv.density 0 (left_mem_Icc.mpr ht)).2
  exact (particleKL_formula hN hp.initial.1 hp.initial.2 hpos hm).1

/-- Theorem 1 with the product, logarithm and normalization displayed
explicitly. The selected densities solve the same equations. At every
time their dissipation terms and both singular actions are finite too. -/
theorem theorem1_integral
    (hN : 0 < N) (ht : 0 < t) (hσ : 0 < σ) (hσN : σ ≤ σN) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hκ : NegSobolev κ) (hκ' : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e) (hr : TorusReference r t c)
    (heq : CompactFluxEquation κ F r e σ t)
    (hsol : EntropySolution ρ e F f κ σN t) :
    let μ := Measure.pi (fun _ : Fin N => torusVolume d)
    let g := fun (p : (Fin N → Cell d) → ℝ) (a : Cell d → ℝ) x =>
      p x * Real.log (p x / ∏ i, a (x i))
    let H := fun p a => (∫ x, g p a x ∂μ) / N
    let M := FirstOrder.coefficient ρ r f t σ σN c
    let k := negativeNorm κ + negativeNorm (kernelDiv κ)
    let estimate := fun s p a =>
      Integrable (g p a) μ ∧ H p a ≤ Real.exp (M * (k + k ^ 2) * s) *
        (H (ρ 0) (r 0) + 1 / N + M * (1 + s * (1 + k ^ 2)) * |σ - σN|)
    Integrable (g (ρ 0) (r 0)) μ ↔
      (∀ᵐ s ∂volume.restrict (Icc 0 t), estimate s (ρ s) (r s)) ∧
      ∃ v q w, ReferenceVersion r v t c ∧ TorusReference v t c ∧
        SpaceTimeFluxEquation κ F v e σ t ∧ ParticleVersion ρ q t ∧
        CompactEntropySolution ρ w e F f κ σN t ∧ ClosedEntropySolution q w e F f κ σN t ∧
        ∀ s ∈ Icc 0 t, DissipationAt q w e f κ σN s ∧ estimate s (q s) (v s) := by
  intro μ g H M k estimate
  have h0 := left_mem_Icc.mpr ht.le
  constructor
  · intro hi
    obtain ⟨w, hw, v, q, hv, hr', heq', hq, hclosed, _, _, htr⟩ :=
      theorem1_closed hN ht hσ hσN hc e hκ hκ' hF hr heq hsol
    have hfin := (hv.initial_integral hN ht.le hw.toProbabilityData).mpr hi
    have ha := (hv.initial_kl ht.le hN hw.toProbabilityData).1.mp hfin
    have hq0 : absoluteKL μ (q 0) ≠ ∞ := by
      rw [absoluteKL, ← densityKL_congr hq.initial (ae_eq_refl _)]
      exact ha
    have hs := (htr hfin).estimate
    refine ⟨?_, v, q, w, hv, hr', heq', hq, hw, hclosed, fun s hst =>
      ⟨hclosed.finiteAt hq0 s hst, (hs s hst).integrable, (hs s hst).bound⟩⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hq.agree, hv.agree] with s hst hp hr0
    have hu := (hs s hst).congr hp.symm hr0
    exact ⟨hu.integrable, hu.bound⟩
  · rintro ⟨_, v, q, w, hv, _, _, hq, _, _, ha⟩
    have h : EntropyAt (q 0) (v 0) (FirstOrder.upper ρ r κ f t σ σN c 0) :=
      ⟨(ha 0 h0).2.1, (ha 0 h0).2.2⟩
    exact (h.congr hq.initial.symm hv.initial).integrable

end JabinWang
