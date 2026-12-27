import JabinWang.WeightedReference

/-!
# Quadratic viscosity error for the weak Sobolev reference

The estimate before the linear comparison retains the finite-particle
correction on the left and a quadratic mismatch on the right. It
applies at positive particle diffusivity and when both diffusivities
vanish. The exponential coefficient uses weighted score moments in
the bounded case and weighted Hessian moments in the odd case.
-/

namespace JabinWang
open MeasureTheory Set Inviscid
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {p : ℝ × Cell d → ℝ} {r : ℝ → Cell d → ℝ}
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {c A L B C G M R U σ τ t : ℝ}

theorem Inviscid.SelectedDensity.transfer_estimate (h : SelectedDensity r p t c B C)
    (ha : Estimate ρ (Function.curry p) M R σ τ G t) : Estimate ρ r M R σ τ G t := by
  unfold Estimate at ha ⊢
  dsimp only at ha ⊢
  have h0 := particleKL_congr (ν := torusVolume d) (ae_eq_refl (ρ 0))
    (show (Function.curry p) 0 =ᵐ[torusVolume d] r 0 from ae_restrict_of_ae h.initial)
  filter_upwards [h.agree, ha] with q hq hu
  rw [← h0, ← particleKL_congr (ν := torusVolume d) (ae_eq_refl (ρ q))
    (show (Function.curry p) q =ᵐ[torusVolume d] r q from ae_restrict_of_ae hq)]
  exact hu

theorem Inviscid.Estimate.mono (h : Estimate ρ r M R σ τ G t) (hR : 0 ≤ R) (hu : M ≤ U) :
    Estimate ρ r U R σ τ G t := by
  unfold Estimate at h ⊢
  dsimp only at h ⊢
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with s hs hst
  have h0 := hst.1
  exact hs.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (by gcongr : M * R * s ≤ U * R * s))) le_rfl)

theorem theorem2_bounded_quadratic (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hc : 0 < c) (hG : 0 ≤ G)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hv : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A)
    (hr : W1Reference r t c B C) (heq : FunctionFluxEquation K F r e σ t)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), WeightedScoreSlice (r q) G) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ → (τ = 0 → σ = 0) →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        Estimate ρ r (coefficient d G) (A + L) σ τ (d * (d * C / c)) t := by
  obtain ⟨J,H,hJ,hvel⟩ := hk.normalize_bounded hd hv
  have eqj := functionFlux_congr heq hJ.agree
  obtain ⟨p,hp⟩ := hr.select ht e.orthonormal hF hJ.kernel eqj
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have hm := hp.weighted_moments hC hc hk.nonneg hk.div_nonneg hG hs hvel hJ.bound
  intro N hN τ hτ hσ ρ w hw
  have hsol := hw.normalize e.orthonormal hJ
  have hi := pairCurrent_of_bound hsol.toProbabilityData hJ.kernel.measurable hvel
  exact hp.transfer_estimate ((hp.positive hc hC).estimate e hN ht hτ hσ hF hJ.kernel hJ.bound
    hJ.zero_div hJ.zero (hp.equation ht.le eqj) hm hsol (fun _ => hi.log (hp.regular hC) hc))

theorem theorem2_odd_quadratic (e : OrthonormalBasis (Fin d) ℝ E)
    (ht : 0 < t) (hc : 0 < c) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L) (ho : EssentialOdd K A)
    (hr : W1Reference r t c B C) (heq : FunctionFluxEquation K F r e σ t)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ → (τ = 0 → σ = 0) →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        Estimate ρ r (coefficient d (slopeConstant d c B M)) (A + L) σ τ (d * (d * C / c)) t := by
  obtain ⟨J,H,hJ⟩ := hk.normalize (Nat.zero_lt_one.trans ho.1)
  have eqj := functionFlux_congr heq hJ.agree
  obtain ⟨u,hu⟩ := hr.select ht e.orthonormal hF hJ.kernel eqj
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have hh : ∀ᵐ q ∂volume.restrict (Icc 0 t), ScoredSlice (r q) (slopeConstant d c B M) := by
    filter_upwards [hs,hu.agree,hr.spatial] with q hq ha hw
    exact hq.scored hM ((hu.regular hC).slices q) hc (fun x => (Real.le_norm_self _).trans
      (hu.bounded (q,x))) ha hw.periodic
  obtain ⟨p,hp,hv⟩ := hu.slope_extension ht hc hh
  have hj := hJ.odd ho
  have hU := slopeConstant_nonneg d c B hM
  have hm := hp.odd_moments hC hc hk.div_nonneg hU hv hj hJ.bound
  have hpos := (hp.positive hc hC).canonical
  obtain ⟨a,ha,hb⟩ := hp.odd_slope hC hc hU hv
  intro N hN τ hτ hσ ρ w hw
  have hsol := hw.normalize e.orthonormal hJ
  refine hp.transfer_estimate (hpos.estimate e hN ht hτ hσ hF hJ.kernel hJ.bound
    hJ.zero_div hJ.zero (hp.equation ht.le eqj) hm hsol ?_)
  intro h0
  exact hj.log_limit hJ.kernel.measurable hpos.toRegularDensity hc hC ha hb
    (hsol.toEnergyPath.weight hτ hF hJ.kernel.divergence.measurable hJ.bound hJ.zero_div h0)

end JabinWang
