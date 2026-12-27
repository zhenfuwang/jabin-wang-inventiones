import JabinWang.Theorem2Quadratic

/-!
# Quadratic mismatch from an explicit lower bound

The bounded kernel case uses the spatial Lipschitz constant and
requires no Hessian. The maximum of the two exponential coefficients
covers both velocity classes with the same viscosity error.
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {A c B C M L σ t : ℝ}

theorem theorem2_lipschitz_quadratic (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hc : 0 < c)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hv : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A)
    (hr : W1Reference r t c B C) (heq : FunctionFluxEquation K F r e σ t) :
    ∀ N : ℕ, 0 < N → ∀ τ, 0 ≤ τ → (τ = 0 → σ = 0) →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        Estimate ρ r (coefficient d (d * (d * C / c))) (A + L) σ τ (d * (d * C / c)) t := by
  obtain ⟨J,H,hJ,hvel⟩ := hk.normalize_bounded hd hv
  have eqj := functionFlux_congr heq hJ.agree
  obtain ⟨p,hp⟩ := hr.select ht e.orthonormal hF hJ.kernel eqj
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have hu := hp.positive hc hC
  have hm := hu.bounded_moments hk.nonneg hk.div_nonneg hvel hJ.bound t
  intro N hN τ hτ hσ ρ w hw
  have hsol := hw.normalize e.orthonormal hJ
  have hi := pairCurrent_of_bound hsol.toProbabilityData hJ.kernel.measurable hvel
  exact hp.transfer_estimate (hu.estimate e hN ht hτ hσ hF hJ.kernel hJ.bound
    hJ.zero_div hJ.zero (hp.equation ht.le eqj) hm hsol (fun _ => hi.log hu.toRegularDensity hc))

noncomputable def hessianCoefficient (d : ℕ) (c B C M : ℝ) :=
  max (coefficient d (d * (d * C / c))) (coefficient d (slopeConstant d c B M))

theorem hessianCoefficient_pos (d : ℕ) (c B C : ℝ) (hM : 0 ≤ M) :
    0 < hessianCoefficient d c B C M :=
  (coefficient_pos _ (slopeConstant_nonneg d c B hM)).trans_le (le_max_right _ _)

theorem theorem2_hessian_quadratic (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hc : 0 < c) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : W1Reference r t c B C) (heq : FunctionFluxEquation K F r e σ t)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), LogHessianSlice (r q) M) :
    ∀ N : ℕ, 0 < N → ∀ τ, 0 ≤ τ → (τ = 0 → σ = 0) →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        Estimate ρ r (hessianCoefficient d c B C M) (A + L) σ τ (d * (d * C / c)) t := by
  intro N hN τ hτ hz ρ w hw
  have hR := add_nonneg hk.nonneg hk.div_nonneg
  rcases hk.velocity with hv | ho
  · exact (theorem2_lipschitz_quadratic e hd ht hc hF hk hv hr heq N hN τ hτ hz ρ w hw).mono
      hR (le_max_left _ _)
  exact (theorem2_odd_quadratic e ht hc hM hF hk ho hr heq hs N hN τ hτ hz ρ w hw).mono
    hR (le_max_right _ _)

end JabinWang
