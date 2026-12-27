import JabinWang.Theorem2Lipschitz
import JabinWang.InviscidSelected
import JabinWang.InviscidBoundedKernel

/-!
# The bounded-kernel case of Theorem 2 at first order

The input density has spatial weak derivatives on almost every time
slice. The estimate uses its original values at time zero and almost
every later time. Both diffusion coefficients may vanish independently.
-/

namespace JabinWang
open MeasureTheory Inviscid

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f D : Cell d → ℝ} {K : Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {c B C A L σ t : ℝ}

/-- A single finite-horizon estimate for all particle numbers and diffusivities. -/
theorem theorem2_bounded (e : OrthonormalBasis (Fin d) ℝ E)
    (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hc : 0 < c)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hv : ∀ j, ∀ᵐ x ∂torusVolume d, |K j x| ≤ A)
    (hr : W1Reference r t c B C) (heq : FunctionFluxEquation K F r e σ t) :
    ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        LinearEstimate ρ r
          (firstOrderConstant d c B (d * C) (d * (d * C / c)) (divergenceSize f) σ t)
          (A + L) σ τ t := by
  obtain ⟨J,H,hJ,hvel⟩ := hk.normalize_bounded hd hv
  have eqj := functionFlux_congr heq hJ.agree
  obtain ⟨p,hp⟩ := hr.select ht e.orthonormal hF hJ.kernel eqj
  have hC := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hr.gradient_nonneg
  have hu := theorem2_lipschitz e ht hσ hF hJ.kernel hk.nonneg hk.div_nonneg
    hvel hJ.bound hJ.zero_div hJ.zero (hp.positive hc hC) (hp.equation ht.le eqj)
  exact fun N hN τ hτ ρ w hw =>
    hp.transfer (hu N hN τ hτ ρ w (hw.normalize e.orthonormal hJ))

end JabinWang
