import JabinWang.InviscidDensitySlope
import JabinWang.InviscidLipschitz
import JabinWang.ReferenceGrowth

/-!
# From score slopes to density slopes

The product of the score and the density is the spatial gradient.
An affine enlargement of the score slope therefore controls the
quotient after time averaging. Its size enters only the justification
of the weak test.
-/

namespace JabinWang.Inviscid
open MeasureTheory

variable {d : ℕ} {p a : ℝ × Cell d → ℝ} {g : ℝ → Fin d → Cell d → ℝ}
  {B C c L : ℝ}

private theorem product_difference {p q u v m r S : ℝ}
    (hp : |p| ≤ B) (hv : |v| ≤ S) (hd : |p-q| ≤ L*r) (hu : |u-v| ≤ m*r) :
    |p*u-q*v| + S * |p-q| ≤ (B*m + 2*S*L) * r := by
  have hB := (abs_nonneg p).trans hp
  have hS := (abs_nonneg v).trans hv
  have hs : |p*u-q*v| ≤ B*(m*r) + S*(L*r) := by
    rw [show p*u-q*v = p*(u-v) + v*(p-q) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hp hu (abs_nonneg _) hB
    · rw [abs_mul]
      exact mul_le_mul hv hd (abs_nonneg _) hS
  exact (add_le_add hs (mul_le_mul_of_nonneg_left hd hS)).trans_eq (by ring)

theorem PositiveReference.density_slope (hr : PositiveReference p g c B C)
    (hL : 0 ≤ L) (hl : ∀ q x y, dist (p (q,x)) (p (q,y)) ≤ L * dist x y)
    (ha : HasLocalExpMoment a) (hs : SlopeControl (quotientGradient p g) a) :
    ∃ v, HasLocalExpMoment v ∧ DensitySlope p g v c C := by
  have hc := hr.positive
  have hC := hr.nonneg
  have hB := (norm_nonneg _).trans (hr.bounded 0)
  let U := B/c
  let V := 2*(C/c)*L/c
  have hu : 0 ≤ U := div_nonneg hB hc.le
  have hv : 0 ≤ V := by unfold V; positivity
  let v := fun z => U * |a z| + V
  have hn (z) : 0 ≤ v z := add_nonneg (mul_nonneg hu (abs_nonneg _)) hv
  refine ⟨v, ha.of_affine_bound (C := U) (B := V)
    ((measurable_const.mul (continuous_abs.measurable.comp ha.1)).add measurable_const)
      (ae_of_all _ fun z => (abs_of_nonneg (hn z)).le), ?_⟩
  filter_upwards [hs] with z hz
  refine ⟨hn z, fun y j => ?_⟩
  have hd := torus_slope (hr.slices z.1).periodic hL (hl z.1) z.2 y
  have he (x) : p (z.1,x) * quotientGradient p g z.1 j x = g z.1 j x :=
    mul_div_cancel₀ _ (hc.trans_le (hr.lower (z.1,x))).ne'
  have hb : |quotientGradient p g z.1 j y| ≤ C/c :=
    quotient_bound hc (hr.lower (z.1,y)) ((hr.slices z.1).bound j y)
  have hy := product_difference (show |p (z.1,z.2)| ≤ B from hr.bounded z) hb hd (hz.2 y j)
  rw [he, he] at hy
  refine hy.trans_eq ?_
  unfold v U V
  rw [abs_of_nonneg hz.1]
  field_simp

end JabinWang.Inviscid
