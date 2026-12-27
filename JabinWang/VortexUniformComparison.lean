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

/-- The constant multiplying the sum of sampling and viscosity errors. -/
def uniformConstant (M A T : ℝ) := Real.exp (M * A * T) * (1 + M * (1 + A * T))

theorem uniformConstant_pos (hM : 0 ≤ M) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    0 < uniformConstant M A T := by
  unfold uniformConstant
  positivity

def errorScale (N : ℕ) (σ τ : ℝ) : ℝ := 1 / N + |σ - τ|

theorem errorScale_nonneg (N : ℕ) (σ τ : ℝ) : 0 ≤ errorScale N σ τ := by
  unfold errorScale
  positivity

theorem linear_bound (hN : 0 < N) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (h0 : particleKL (torusVolume 2) (ρ 0) (r 0) = 0) (hl : ClosedLinear ρ r M A σ τ T) :
    intervalKL ρ r T ≤ ENNReal.ofReal (uniformConstant M A T * errorScale N σ τ) := by
  apply iSup₂_le
  intro s hs
  have hs₀ := hs.1
  have hT := hs.1.trans hs.2
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : 1 / (N : ℝ≥0∞) = ENNReal.ofReal (1 / (N : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  have hr := hl s hs
  dsimp only at hr
  rw [h0, zero_add, he, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hr
  refine hr.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold uniformConstant
  rw [mul_assoc (Real.exp (M * A * T))]
  have hle : M * (1 + A * s) ≤ M * (1 + A * T) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hA)) hM
  have hscale : 1 / (N : ℝ) ≤ errorScale N σ τ := le_add_of_nonneg_right (abs_nonneg _)
  have habs : |σ - τ| ≤ errorScale N σ τ := le_add_of_nonneg_left (by positivity)
  refine mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hM hA))) ?_ (by positivity) (Real.exp_pos _).le
  rw [add_mul 1 (M * _), one_mul]
  exact add_le_add hscale (mul_le_mul hle habs (abs_nonneg _) (by positivity))

end

end SquareGreen

end JabinWang
