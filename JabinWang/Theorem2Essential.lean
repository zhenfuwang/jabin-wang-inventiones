import JabinWang.InviscidEssential
import JabinWang.Theorem2Joint

/-!
# Smooth comparison with essential kernel bounds

Choose representatives once for the whole family. Replacing the
kernels leaves the reference distributions unchanged, so the original
pointwise equation is sufficient.
-/

namespace JabinWang
open MeasureTheory Inviscid

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {r : ℝ → Cell d → ℝ} {σ t c A L : ℝ}

/-- The full compact particle equation, with ordinary or Delort
pairings and no prescribed values at zero. -/
theorem theorem2_essential (hd : 0 < d) (ht : 0 < t) (hσ : 0 ≤ σ) (hc : 0 < c)
    (he : Orthonormal ℝ e) (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L)
    (hr : SmoothReference r t c)
    (heq : PointwiseReferenceEquation (functionKernel K) F f r e σ t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ), 0 < N → ∀ τ, 0 ≤ τ →
      ∀ (ρ : ℝ → (Fin N → Cell d) → ℝ) w, WeakSolution ρ w e F f K D A τ t →
        LinearEstimate ρ r M (A + L) σ τ t := by
  obtain ⟨J, H, hJ⟩ := hk.normalize hd
  rw [functionKernel_congr hJ.agree] at heq
  obtain ⟨M, hM, hu⟩ := theorem2_joint ht hσ hc he hF hJ.kernel hk.nonneg hk.div_nonneg
    hJ.velocity hJ.bound hJ.zero_div hJ.zero hr heq
  exact ⟨M, hM, fun N hN τ hτ ρ w hp =>
    hu N hN τ hτ ρ w ((hp.normalize he hJ).joint he hJ.kernel.measurable)⟩

/-- The energy bound (15) from the original divergence representative.
No interaction term or choice of the weak velocity product is needed. -/
theorem estimate15_essential {ρ : ℝ → (Fin N → Cell d) → ℝ}
    {w : Fin N → ℝ × (Fin N → Cell d) → E} {τ : ℝ} (hd : 0 < d) (hτ : 0 ≤ τ)
    (hF : BoundedDivergence F f e) (hk : EssentialKernel K D A L) (hp : EnergyPath ρ w f D τ t) :
    ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      absoluteKL (jointVolume N d) (ρ s) + ENNReal.ofReal τ * totalFisher ρ w s ≤
        absoluteKL (jointVolume N d) (ρ 0) + ENNReal.ofReal (N * s * (divergenceSize f + L)) := by
  obtain ⟨H, hH, hb⟩ := bounded_representative hd hk.div_nonneg hk.div_measurable
    hk.div_periodic hk.bound
  exact (hp.congr_div hH.agree).estimate15 hτ hF hH.measurable hb hH.zero

end JabinWang
