import JabinWang.InverseDistance
import JabinWang.InviscidPeriodicLipschitz
import JabinWang.InviscidSlopeSup
import JabinWang.Lemma5Real

/-!
# Conical cutoffs on the two-dimensional torus
-/

namespace JabinWang
open MeasureTheory Set Filter Finset Morrey Inviscid
open scoped ENNReal NNReal Topology

namespace Morrey

noncomputable section

variable {m n : ℕ} {q A B C : ℝ} {x : Cell 2}

theorem projection_dist (x y : Cell 2) :
    dist (torusPoint x) (torusPoint y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun j => le_trans ?_ (dist_le_pi_dist x y j)
  rw [dist_eq_norm,dist_eq_norm]
  change ‖(x j : AddCircle (1:ℝ)) - (y j : AddCircle (1:ℝ))‖ ≤ _
  rw [← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem diameter_half (x : Cell 2) : ‖torusPoint x‖ ≤ 1/2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun i => ?_
  simpa using AddCircle.norm_le_half_period 1 (x := torusPoint x i) one_ne_zero

def scale (n : ℕ) : ℝ := 2 ^ (n+1)

theorem scale_pos (n) : 0 < scale n := by unfold scale; positivity

theorem scale_succ (n) : scale (n+1) = scale n * 2 := by
  unfold scale
  rw [pow_succ]

def cone (n : ℕ) (x : Cell 2) : ℝ := max 0 (1 - scale n * ‖torusPoint x‖)

theorem cone_lipschitz (n) : LipschitzWith ⟨scale n,(scale_pos n).le⟩ (cone n) := by
  unfold cone
  apply LipschitzWith.const_max
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq,sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (scale_pos n)]
  refine mul_le_mul_of_nonneg_left ?_ (scale_pos n).le
  rw [abs_sub_comm]
  exact (abs_norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).symm.le.trans (projection_dist x y))

theorem cone_periodic (n) : CellLipschitz (cone n) :=
  ⟨fun b x => by simp only [cone,torusPoint_int_add b x],_,cone_lipschitz n⟩

theorem cone_center (n) : cone n 0 = 1 := by
  have hz : torusPoint (0 : Cell 2) = 0 := by ext; simp [torusPoint]
  simp [cone,hz]

def opposite : Cell 2 := fun _ => 1/2

theorem cone_opposite (n) : cone n opposite = 0 := by
  have h : 1/2 ≤ ‖torusPoint opposite‖ := by
    refine le_trans ?_ (norm_le_pi_norm (torusPoint opposite) 0)
    change 1/2 ≤ ‖((1/2:ℝ) : AddCircle (1:ℝ))‖
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by norm_num)]
    norm_num
  have h₂ : 2 ≤ scale n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left 1 n)
  exact max_eq_left (sub_nonpos.mpr (by nlinarith))

theorem cone_partial_zero (j : Fin 2) (hx : 1 / scale n < ‖torusPoint x‖) :
    cellPartial j (cone n) x = 0 := by
  have he : cone n =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [continuous_torusPoint.norm.continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    exact max_eq_left (sub_nonpos.mpr (by
      rw [mul_comm]
      exact ((div_lt_iff₀ (scale_pos n)).mp hy).le))
  simp [cellPartial,he.fderiv_eq]

end
end Morrey
end JabinWang
