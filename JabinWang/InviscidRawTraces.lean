import JabinWang.InviscidClosedFamily
import JabinWang.Definition2Traces

/-!
# Prescribed particle traces in Theorem 2

Whenever the input laws are already weakly continuous, their values
give the selected traces at every time. A single prescribed essential
limit also suffices to evaluate the energy inequality at that time.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ}
  {K : Fin d → Cell d → ℝ} {τ σ t A L c M U G s : ℝ}
  {r v : ℝ → Cell d → ℝ}

theorem ClosedFlow.trace (h : ClosedFlow ρ q w e F f K D A L τ t)
    (hs : s ∈ Icc 0 t) {p : (Fin N → Cell d) → ℝ}
    (hc : JointConvergence ρ p (traceFilter t s)) : q s =ᵐ[jointVolume N d] p :=
  h.traces.choose_spec.eq_of_jointConvergence hs hc

theorem ClosedFlow.energy_at (h : ClosedFlow ρ q w e F f K D A L τ t)
    (hs : s ∈ Icc 0 t) (hc : JointConvergence ρ (ρ s) (traceFilter t s)) :
    FunctionDissipation ρ w f D τ s ∧
    absoluteKL (jointVolume N d) (ρ s) + ENNReal.ofReal τ * totalFisher ρ w s ≤
      absoluteKL (jointVolume N d) (ρ 0) + ENNReal.ofReal (N * s * (divergenceSize f + L)) := by
  have hv := h.version
  have he := (h.trace hs hc).symm
  dsimp only [FunctionDissipation, absoluteKL, jointVolume]
  rw [densityKL_congr he (ae_eq_refl _), densityKL_congr hv.initial (ae_eq_refl _),
    hv.totalFisher hs.2, hv.law hs.2]
  exact ⟨h.solution.dissipation_all s hs, h.solution.energy s hs⟩

theorem ClosedFamily.continuous (h : ClosedFamily r v e F f K D A L c M U G σ t)
    (hN : 0 < N) (ht : 0 < t) (hτ : 0 ≤ τ) (hw : WeakSolution ρ w e F f K D A τ t)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞)
    (hr : ContinuousOn (Function.uncurry r) (Icc 0 t ×ˢ univ))
    (hp : JointTraceContinuous ρ t) :
    (∀ s ∈ Icc 0 t, FunctionDissipation ρ w f D τ s ∧
      absoluteKL (jointVolume N d) (ρ s) + ENNReal.ofReal τ * totalFisher ρ w s ≤
        absoluteKL (jointVolume N d) (ρ 0) + ENNReal.ofReal (N * s * (divergenceSize f + L))) ∧
    ClosedLinear ρ r M (A + L) σ τ t ∧
    ((τ = 0 → σ = 0) → ClosedQuadratic ρ r U (A + L) σ τ G t) := by
  obtain ⟨q, hq, hb⟩ := h.apply hN hτ hw h0
  have hc (s) (hs : s ∈ Icc 0 t) : JointConvergence ρ (ρ s) (traceFilter t s) :=
    fun φ hφ => (hp φ hφ s hs).tendsto.mono_left (traceFilter_le _ _)
  have he (s) (hs : s ∈ Icc 0 t) :
      particleKL (torusVolume d) (q s) (v s) = particleKL (torusVolume d) (ρ s) (r s) := by
    rw [h.reference.eq_of_continuous ht hr h.reference.agree hs]
    exact particleKL_congr (hq.trace hs (hc s hs)) (ae_eq_refl _)
  refine ⟨fun s hs => hq.energy_at hs (hc s hs), ?_, ?_⟩
  · intro s hs
    simpa only [he s hs, hb.initial] using hb.linear s hs
  · intro hz s hs
    simpa only [he s hs, hb.initial] using hb.quadratic hz s hs

end JabinWang.Inviscid
