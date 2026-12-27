import JabinWang.Theorem1W1Law
import JabinWang.Proposition1

/-!
# Proposition 1 supplies its own endpoint solution
-/

namespace JabinWang

open MeasureTheory Set Filter InteractionFields
open scoped ENNReal Topology RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s σ τ θ β K G B c M : ℝ}

open Inviscid

variable {p : ℝ × Cell d → ℝ} {B' C : ℝ}

open FirstOrder
open RoughReference

variable {T : ℝ}

/-- The closed curve provided by Proposition 1 already has the endpoint
property. There is no need to select another particle representative. -/
theorem Proposition1Solution.endpoint {p : (Fin N → Cell d) → ℝ}
    (e : OrthonormalBasis (Fin d) ℝ E) (h : Proposition1Solution p ρ w e F f κ θ τ T)
    (hT : 0 < T) (hτ : 0 < τ) (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ))
    (hF : BoundedDivergence F f e)
    (h0 : absoluteKL (Measure.pi fun _ => torusVolume d) (ρ 0) ≠ ∞) :
    EndpointSolution ρ ρ w e F f κ τ T := by
  have hq := h.toClosedEntropySolution
  have hv : ParticleVersion ρ ρ T :=
    ⟨hq.measurable, hq.measurable, ae_eq_refl _, ae_of_all _ fun _ => ae_eq_refl _⟩
  have ht := right_mem_Icc.mpr hT.le
  obtain ⟨D, htr⟩ := h.traces
  have hi := hq.equation_iff_current hT hτ e hk hd hF.measurable h0 hv htr ht
  have hc := hi.mp (h.equation_at T ht)
  exact ⟨hv, hq, ⟨D, htr⟩, fun s hs => h.equation_at s ⟨hs.1, hs.2.le⟩,
    hi, fun _ => h.limit, fun _ => hc, fun _ => hc⟩

theorem Proposition1Solution.w1_law {p : (Fin N → Cell d) → ℝ}
    (hN : 0 < N) (hτ : 0 < τ) (hT : 0 < T) (hσ : 0 < σ) (hc : 0 < c)
    (e : OrthonormalBasis (Fin d) ℝ E)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (hF : BoundedDivergence F f e)
    (hr : W1Reference r T c B C) (heq : CompactFluxEquation κ F r e σ T)
    (hv : ReferenceVersion r v T c) (h : Proposition1Solution p ρ w e F f κ θ τ T)
    (hi : particleKL (torusVolume d) (ρ 0) (r 0) ≠ ∞) :
    SelectedLaw ρ ρ r v e F f κ T σ τ c := by
  have h0 := (hv.initial_kl hT.le hN h.toCompactEntropySolution.toProbabilityData).1.mp hi
  have hep := h.endpoint e hT hτ hk hd hF h0
  have hu := conclusions hN hT hτ e hk hd hF h0 hep hc hr heq hv
  exact ⟨hep.version, ⟨w, h.toCompactEntropySolution, h.toClosedEntropySolution⟩,
    hu.quadratic, (hu.initial hσ).original, fun _ => hu.shifted τ hτ le_rfl⟩

end JabinWang
