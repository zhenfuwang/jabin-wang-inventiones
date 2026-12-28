import JabinWang.TorusWeakChain
import JabinWang.LogDensityHessian

/-!
# Differentiating the logarithm twice in the weak sense
-/

namespace JabinWang

open MeasureTheory Filter Set Finset FirstOrder Inviscid
open scoped ENNReal NNReal Topology ContDiff

variable {d n : ℕ} {j : Fin d} {u v f g : Cell d → ℝ}
  {s b : Fin d → Cell d → ℝ} {H : Fin d → Fin d → Cell d → ℝ}
  {r : ℝ → Cell d → ℝ} {p t T M B C R G L c : ℝ}

namespace Inviscid

noncomputable def logFirst (u : Cell d → ℝ) (s : Fin d → Cell d → ℝ) (j : Fin d) (x : Cell d) :=
  (u x)⁻¹ * s j x

noncomputable def logRow (u : Cell d → ℝ) (s : Fin d → Cell d → ℝ)
    (H : Fin d → Fin d → Cell d → ℝ) (j i : Fin d) (x : Cell d) :=
  H j i x * (u x)⁻¹ + s j x * (-((u x)^2)⁻¹ * s i x)

theorem reciprocal_grad_bound {x : Cell d} (hc : 0 < c) (hl : c ≤ u x)
    (hb : |s j x| ≤ C) :
    |-((u x)^2)⁻¹ * s j x| ≤ (c^2)⁻¹ * C := by
  rw [abs_mul,abs_neg,abs_inv,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul ((inv_le_inv₀ (by have := hc.trans_le hl; positivity)
    (by positivity)).mpr (pow_le_pow_left₀ hc.le hl _)) hb (abs_nonneg _) (by positivity)

theorem logFirst_bound {x : Cell d} (hc : 0 < c) (hl : c ≤ u x) (hb : |s j x| ≤ C) :
    |logFirst u s j x| ≤ c⁻¹ * C := by
  rw [logFirst,abs_mul,abs_inv,abs_of_pos (hc.trans_le hl)]
  exact mul_le_mul ((inv_le_inv₀ (hc.trans_le hl) hc).mpr hl) hb (abs_nonneg _) (by positivity)

theorem logRow_bound {x : Cell d} (hc : 0 < c) (hl : c ≤ u x)
    (hb : ∀ j, |s j x| ≤ C) (H : Fin d → Fin d → Cell d → ℝ) (j i : Fin d) :
    |logRow u s H j i x| ≤ c⁻¹ * |H j i x| + C * ((c^2)⁻¹ * C) := by
  have hC := (abs_nonneg _).trans (hb j)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_inv,abs_of_pos (hc.trans_le hl),mul_comm]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hc.trans_le hl) hc).mpr hl) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul (hb j) (reciprocal_grad_bound hc hl (hb i)) (abs_nonneg _) hC

end Inviscid

theorem TorusWeakHessian.logarithm (hw : TorusWeakHessian u s H) (hC : 0 ≤ C)
    (hs : ∀ j, ∀ᵐ x ∂volume, |s j x| ≤ C)
    (hc : 0 < c) (hr : ∀ᵐ x ∂volume, u x ∈ Icc c B) :
    TorusWeakHessian (fun x => Real.log (u x)) (logFirst u s) (logRow u s H) := by
  have hi := hw.gradient.reciprocal hC hs hc hr
  have hb : ∀ᵐ x ∂volume, |(u x)⁻¹| ≤ c⁻¹ := by
    filter_upwards [hr] with x hx
    rw [abs_inv,abs_of_pos (hc.trans_le hx.1)]
    exact (inv_le_inv₀ (hc.trans_le hx.1) hc).mpr hx.1
  have hd (j) : ∀ᵐ x ∂volume, |-((u x)^2)⁻¹ * s j x| ≤ (c^2)⁻¹ * C := by
    filter_upwards [hr,hs j] with x hx hy
    exact reciprocal_grad_bound hc hx.1 hy
  refine ⟨hw.gradient.logarithm hC hs hc hr,fun j => ?_⟩
  have he : logFirst u s j = fun x => s j x * (u x)⁻¹ := funext fun _ => mul_comm _ _
  rw [he]
  exact (hw.rows j).mul_weak hi (by positivity) (by positivity) hb hd
end JabinWang
