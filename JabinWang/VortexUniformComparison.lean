import JabinWang.InviscidProductRates
import JabinWang.VortexProductLaw
import JabinWang.InviscidSmoothSlab

/-!
# A single pair of entropy estimates for all positive particle viscosities
-/

namespace JabinWang
namespace SquareGreen

open MeasureTheory Set Filter Inviscid
open scoped ENNReal Topology

noncomputable section

variable {N : ℕ} {T t σ τ c B J M Γ A U G : ℝ} {r v : ℝ → Cell 2 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin 2 → E} {ρ : ℝ → (Fin N → Cell 2) → ℝ}

/-- The linear coefficient is positive. The same constants apply to
every particle count and every positive particle viscosity. -/
structure ComparisonData (r v : ℝ → Cell 2 → ℝ) (e : Fin 2 → E)
    (Γ σ T c M U G : ℝ) : Prop where
  pos : 0 < M
  family : ClosedFamily r v e 0 0 (biot Γ) 0 (|Γ| * distanceBound) 0 c M U G σ T

theorem smooth_comparison (e : OrthonormalBasis (Fin 2) ℝ E)
    (hT : 0 < T) (hσ : 0 ≤ σ) (hc : 0 < c)
    (hr : SmoothReference r T c) (he : Equation4 Γ r σ T) :
    ∃ v c' M U G, ComparisonData r v e Γ σ T c' M U G := by
  obtain ⟨B,hb⟩ := hr.w1Reference hT.le hc.le
  obtain ⟨J,H,hJ,hH,hh⟩ := hr.log_controls hc
  obtain ⟨_,_,hs⟩ := ((hr.regularity hT.le).data (referenceExponent_mem 2)).1.spatial
  have hflux := (equation4_iff_flux hT.le hs).mp he
  obtain ⟨v,hv⟩ := theorem2_vorticity e hT hσ hJ hH hb hflux
    ((ae_restrict_mem measurableSet_Icc).mono fun s h => (hh s h).1)
    ((ae_restrict_mem measurableSet_Icc).mono fun s h => (hh s h).2)
  exact ⟨v, _, _, _, _, theorem2Constant_pos 2 hJ hH le_rfl hσ hT.le B, hv⟩

export Inviscid (uniformConstant uniformConstant_pos errorScale errorScale_nonneg linear_bound)

end

end SquareGreen

end JabinWang
