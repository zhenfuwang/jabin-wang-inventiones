import JabinWang.SkewReferenceInvariance
import JabinWang.Theorem1Skew

/-!
# The same estimates and traces for every bounded skew potential
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G : ℝ} {p : Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A A' : Potential d} {D : Cell d → E} {φ ψ : SpaceTime N d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

variable {Δ : KernelDistribution d}

theorem same_of_potential (h : IsPotential Δ A.coeff) (h' : IsPotential Δ A'.coeff) :
    SameDrift A A' :=
  fun j u hu => (h j u hu).symm.trans (h' j u hu)

theorem SameDrift.selected (h : SameDrift A A') (hq : Selected A ρ q w e F f κ τ T) :
    Selected A' ρ q w e F f κ τ T :=
  ⟨hq.version,⟨(h.solution_iff (hq.prepared.gradients le_rfl)).mp hq.prepared.solution,
    hq.prepared.initial,hq.prepared.testing,hq.prepared.uniform,hq.prepared.fisher⟩,hq.traces⟩

/-- The selected paths, signed balance, relative Fisher control and both
upper bounds are retained when choosing any other potential for the drift. -/
theorem SameDrift.comparison (h : SameDrift A A') (hT : 0 < T) (he : Orthonormal ℝ e)
    (hk : NegSobolev κ) (hF : BoundedDivergence F f e)
    (hu : Comparison A ρ q w r v e F f κ T σ τ c)
    (hi : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ⊤) :
    Comparison A' ρ q w r v e F f κ T σ τ c := by
  obtain ⟨B,C,hv,hp⟩ := hu.regularity
  have hr := (h.reference_iff hv hT.le).mp hu.equation
  obtain ⟨hs,ht,hc⟩ := hu.finite hi
  have hs' := h.selected hs
  have hq := hs'.prepared.solution
  exact ⟨hu.reference,hu.regularity,hr,hr.full hp hv.gradient_nonneg hT he hF hk,
    hu.version,hq.congr hu.version.symm,
    ⟨hq,hu.solution.nonneg,hu.solution.mass,hu.solution.inequality,hu.solution.finiteAt⟩,
    hu.invariant,hu.quadratic,hu.uniform,hu.upper,fun _ => ⟨hs',ht,hc⟩⟩

/-- Only distributional equality of the velocities is needed to compare
the two equations. The input matrices can be different. -/
theorem simultaneous (hN : 0 < N) (hT : 0 < T) (hσ : 0 < σ) (hle : σ ≤ τ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C)
    (hΔ : IsPotential Δ A.coeff) (hΔ' : IsPotential Δ A'.coeff)
    (heq : ReferenceEquation A κ F r e σ T)
    (hsol : Solution A' ρ w e F f κ τ T) (h₀ : absoluteKL (base N d) (ρ 0) ≠ ⊤) :
    ∃ v q, ∀ M : Potential d, IsPotential Δ M.coeff →
      Comparison M ρ q w r v e F f κ T σ τ c := by
  have hr' := ((same_of_potential hΔ hΔ').reference_iff hr hT.le).mp heq
  obtain ⟨v,hv⟩ := uniform hT hc e hk hd hF hr hr'
  obtain ⟨q,hq⟩ := hv.compare hN hT hσ hle hc hr hsol
  have hi := (hq.reference.initial_kl hT.le hN hsol.toProbabilityData).1.mpr h₀
  exact ⟨v,q,fun _ hm => (same_of_potential hΔ' hm).comparison hT e.orthonormal hk hF hq hi⟩

end Skew

end

end JabinWang
