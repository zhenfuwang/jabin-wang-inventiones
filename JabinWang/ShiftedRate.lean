import JabinWang.ShiftedCoercivity
import JabinWang.ShiftedWitness

/-!
# A common exponential rate and a positive coefficient for the shifted costs
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype J]
  {K T σ : ℝ}

def shiftRate (K : ℝ) := 4 * (K + 1)
def shiftFactor (K T σ : ℝ) := exp (-shiftRate K * T) * min 1 (σ / 2)

theorem shiftFactor_pos (K T : ℝ) (hσ : 0 < σ) : 0 < shiftFactor K T σ :=
  mul_pos (exp_pos _) (lt_min one_pos (half_pos hσ))

namespace Production

def Envelope (P : Production μ J) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ᵐ x ∂μ, |P.f x| + ∑ j, P.U j x ^ 2 / (2 * P.σ) ≤ K

theorem envelope (P : Production μ J) : ∃ K, P.Envelope K := by
  have h : MemLp (fun x => |P.f x| + ∑ j, P.U j x ^ 2 / (2 * P.σ)) ⊤ μ := by
    refine P.divergence.norm.add (memLp_finset_sum _ fun j _ => ?_)
    simp only [pow_two,div_eq_mul_inv]
    exact (bounded_product (P.potential j) (P.potential j)).mul_const _
  obtain ⟨g,he,_,B,hB⟩ := bounded_version h
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  filter_upwards [he] with x hx
  rw [hx]
  exact (le_abs_self _).trans ((hB x).trans (le_max_right _ _))

end Production

theorem ShiftMix.discount (M : ShiftMix) (hp : 0 < p) (hσ : 0 < σ) (w U : J → ℝ)
    {f s : ℝ} (hK : |f| + ∑ j, U j ^ 2 / (2*σ) ≤ K) (hs : s ≤ T) :
    shiftFactor K T σ * (M.curvature p * (p ^ 2 + ∑ j, w j ^ 2)) ≤
    exp (-shiftRate K * s) * (shiftRate K * M.cost p + M.pressure p * f +
      M.curvature p * ∑ j, (σ * w j ^ 2 - p * w j * U j)) := by
  have hk : 0 ≤ K := le_trans (by positivity) hK
  have hr : 0 ≤ shiftRate K := by unfold shiftRate; positivity
  have hh : exp (-shiftRate K * T) ≤ exp (-shiftRate K * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr hr))
  have hc := M.curvature_nonneg hp.le
  rw [shiftFactor,mul_assoc]
  refine mul_le_mul hh (le_trans ?_ (M.coercive hp hσ w U hK))
    (by positivity) (exp_pos _).le
  rw [mul_left_comm (min _ _),mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc
  · exact mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

end

end Existence

end JabinWang
