import JabinWang.InviscidLogTest
import JabinWang.InviscidReferenceBalance
import JabinWang.InviscidReferenceSource
import JabinWang.InviscidHorizon

/-!
# Relative entropy with a spatially Lipschitz reference

A continuous positive representative with bounded spatial weak
derivatives suffices for the logarithmic testing argument. The
equation is used only through compactly supported periodic tests.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {σ τ t c A L C B M : ℝ} {p : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ}

structure PositiveReference (p : ℝ × Cell d → ℝ) (g : ℝ → Fin d → Cell d → ℝ)
    (c B C : ℝ) : Prop extends RegularDensity p g c B C where
  positive : 0 < c
  mass : ∀ q, (∫ x, p (q,x) ∂torusVolume d) = 1
  nonneg : 0 ≤ C

namespace PositiveReference

theorem bounded_moments (h : PositiveReference p g c B C) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hv : ∀ j x, |K j x| ≤ A) (hb : ∀ x, |D x| ≤ L) (t : ℝ) :
    MomentPath K D (Function.curry p) (quotientGradient p g) A L (d * (C / c)) t := by
  have hc := h.positive
  have hC := h.nonneg
  have hg := h.toRegularDensity.score hc t
  refine ⟨hg.measurable, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
  have hs := h.toRegularDensity.score_slice hc (h.mass q)
  exact ⟨hs, hA, hL, by positivity, hb, Or.inl ⟨hv, hs.growth (div_nonneg hC hc.le)
    (hg.bound q hq)⟩⟩

theorem admissible (e : OrthonormalBasis (Fin d) ℝ E) (hr : PositiveReference p g c B C)
    (ht : 0 < t) (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (h : FunctionFluxEquation K F (Function.curry p) e σ t)
    (hp : TestingData ρ w e F f K D σ τ t) (ha : LogPairLimit ρ K p g t) :
    Admissible ρ w e F f K D σ τ t
      (referenceFields e F f K D σ (Function.curry p) (quotientGradient p g)) := by
  obtain ⟨_, hb⟩ := transport_control e hF hk hr.toRegularDensity
  have hbal := heat_balance_of_flux e.orthonormal hF hk hr.toRegularDensity
    hb.locally_integrable ht h
  have had := hp.log_test hr.positive hr.toRegularDensity hb hbal ha
  unfold logFields at had
  rw [heat_source_eq e F f σ hk hr.toRegularDensity hr.positive hr.mass] at had
  exact had

theorem estimate (e : OrthonormalBasis (Fin d) ℝ E) (hr : PositiveReference p g c B C)
    (hN : 0 < N) (ht : 0 < t) (hτ : 0 ≤ τ) (hσ : τ = 0 → σ = 0)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) (hz' : ∀ j, K j 0 = 0)
    (h : FunctionFluxEquation K F (Function.curry p) e σ t)
    (hm : MomentPath K D (Function.curry p) (quotientGradient p g) A L M t)
    (hp : Solution ρ w e F f K D τ t)
    (ha : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞ → LogPairLimit ρ K p g t) :
    Estimate ρ (Function.curry p) (coefficient d M) (A + L) σ τ (d * (C / c)) t := by
  have hc := hr.positive
  have hl := hr.toRegularDensity.path hc hr.mass t
  refine estimate_of_log_test hN ht hτ hσ hp.toEnergyPath hl hF hk hm hz
    (fun _ => (hr.toRegularDensity.score hc t).score e.orthonormal) ?_
  intro h0
  exact hr.admissible e ht hF hk h
    (hp.testing e ht.le hτ hσ h0 hF hk.divergence.measurable hb hz hk.measurable hz') (ha h0)

theorem linear (e : OrthonormalBasis (Fin d) ℝ E) (hr : PositiveReference p g c B C)
    (hN : 0 < N) (ht : 0 < t) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hF : BoundedDivergence F f e) (hk : IntegrableKernel K D)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0) (hz' : ∀ j, K j 0 = 0)
    (h : FunctionFluxEquation K F (Function.curry p) e σ t)
    (hm : MomentPath K D (Function.curry p) (quotientGradient p g) A L M t)
    (hp : Solution ρ w e F f K D τ t)
    (ha : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞ → LogPairLimit ρ K p g t) :
    LinearEstimate ρ (Function.curry p)
      (horizonConstant (coefficient d M) (d * (C / c)) (max (-Real.log c) (Real.log B))
        (divergenceSize f) σ t) (A + L) σ τ t :=
  hp.toEnergyPath.linear hN ht.le hσ hτ hA hL (coefficient_pos d hM).le
    (hr.toRegularDensity.path hr.positive hr.mass t) hF hk.divergence.measurable hb hz
    fun hle => hr.estimate e hN ht hτ (by intro hzero; linarith) hF hk hb hz hz' h hm hp ha

end PositiveReference
end JabinWang.Inviscid
