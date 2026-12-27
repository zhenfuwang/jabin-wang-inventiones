import JabinWang.InviscidOddReference
import JabinWang.Theorem2Bounded

/-!
# Theorem 2 for an odd velocity with a slope moment

The velocity is allowed an inverse-distance singularity. The input
score has a continuous version with the one-sided moment bound of
Section 2.7. Neither a joint choice of the slope witnesses nor
absolute integrability of the oriented particle terms is required.
-/

namespace JabinWang
open MeasureTheory Set Inviscid

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {c B C A L M σ t : ℝ}

theorem theorem2_odd_selected (e : OrthonormalBasis (Fin d) ℝ E)
    (ht : 0 < t) (hσ : 0 ≤ σ) (hc : 0 < c) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (ho : EssentialOdd K A)
    (hr : W1Reference r t c B C) (heq : FunctionFluxEquation K F r e σ t)
    (hs : ∀ p, SelectedDensity r p t c B (d * C) →
      ∀ᵐ q ∂volume.restrict (Icc 0 t), ScoredSlice (r q) M) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        LinearEstimate ρ r (firstOrderConstant d c B (d * C) M (divergenceSize f) σ t)
          (A + L) σ τ t := by
  obtain ⟨J,H,hJ⟩ := hk.normalize (Nat.zero_lt_one.trans ho.1)
  have eqj := functionFlux_congr heq hJ.agree
  obtain ⟨u,hu⟩ := hr.select ht e.orthonormal hF hJ.kernel eqj
  obtain ⟨p,hp,hv⟩ := hu.slope_extension ht hc (hs u hu)
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have hj := hJ.odd ho
  have hm := hp.odd_moments hC hc hk.div_nonneg hM hv hj hJ.bound
  have hpos := (hp.positive hc hC).canonical
  obtain ⟨a,ha,hb⟩ := hp.odd_slope hC hc hM hv
  intro N hN τ hτ ρ w hw
  have hsol := hw.normalize e.orthonormal hJ
  refine hp.transfer (hpos.linear e hN ht hτ hσ hF hJ.kernel hk.nonneg hk.div_nonneg hM
    hJ.bound hJ.zero_div hJ.zero (hp.equation ht.le eqj) hm hsol ?_)
  intro h0
  exact hj.log_limit hJ.kernel.measurable hpos.toRegularDensity hc hC ha hb
    (hsol.toEnergyPath.weight hτ hF hJ.kernel.divergence.measurable hJ.bound hJ.zero_div h0)

theorem theorem2_odd (e : OrthonormalBasis (Fin d) ℝ E)
    (ht : 0 < t) (hσ : 0 ≤ σ) (hc : 0 < c) (hM : 0 ≤ M)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (ho : EssentialOdd K A)
    (hr : W1Reference r t c B C) (heq : FunctionFluxEquation K F r e σ t)
    (hs : ∀ᵐ q ∂volume.restrict (Icc 0 t), ScoredSlice (r q) M) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        LinearEstimate ρ r (firstOrderConstant d c B (d * C) M (divergenceSize f) σ t)
          (A + L) σ τ t :=
  theorem2_odd_selected e ht hσ hc hM hF hk ho hr heq (fun _ _ => hs)

end JabinWang
