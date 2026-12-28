import JabinWang.CurvatureRates
import JabinWang.SmoothReference

/-!
# Finiteness of the rate for a smooth reference solution
-/

namespace JabinWang

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ q : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {u w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {I D H : ℝ → ℝ} {s T σ τ β M B C c : ℝ}

open Inviscid RoughReference FirstOrder
variable {R A G J K : ℝ}

/-- A uniform bound on all the classical second derivatives controls
the time rate computed on the canonical weak derivatives. -/
theorem SmoothReference.curvature_finite (h : SmoothReference r T c) :
    curvatureRate r T ≠ ⊤ := by
  obtain ⟨A,hA,hf⟩ := h.fields
  obtain ⟨M,hm⟩ := h.slab
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (curvatureRate_of_slope hA ?_)
  intro p hp
  filter_upwards [hf,hm.spatial] with s hs hr
  intro k
  have he : canonicalHess r s k =ᵐ[torusVolume d] (classicalFields r s).hess k :=
    ae_restrict_of_ae (hr.canonicalHess_eq k)
  have ha := (hs (ENNReal.ofReal p)).2.2 k
  change MemLp (canonicalHess r s k) (ENNReal.ofReal p) (torusVolume d) ∧
    (eLpNorm (canonicalHess r s k) (ENNReal.ofReal p) (torusVolume d)).toReal ≤ p * A
  refine ⟨ha.mem.ae_eq he.symm,?_⟩
  rw [eLpNorm_congr_ae he]
  exact ha.bound.trans (le_mul_of_one_le_left hA hp)
end JabinWang
