import JabinWang.GreenNormalization

/-!
# Concentration of the normalized charge at the pole
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Metric Concentration

theorem kernel_away (hm : 1 < m) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ y ∈ testCell m, r ≤ dist y (-offset m) →
      kernel n y ≤ scale n * C := by
  let s := poleOrder m
  have hs : 0 ≤ s := pole_nonneg hm
  have hb := floorMass_pos hm
  refine ⟨2 * (s+1) * (r^2)^(-(s+2)) / floorMass m,by positivity,fun n y hy hx => ?_⟩
  rw [dist_eq_norm,sub_neg_eq_add,← radius_eq hy] at hx
  have hn := (scale_mem n).1
  have hu : r^2 ≤ shifted (scale n) y :=
    (pow_le_pow_left₀ hr.le hx 2).trans
      ((square_lower hy).trans (le_add_of_nonneg_left hn.le))
  have hh : barrier (scale n) (s+2) y ≤ (r^2)^(-(s+2)) :=
    rpow_le_rpow_of_nonpos (by positivity) hu (by linarith)
  rw [kernel,← mul_div_assoc]
  refine div_le_div₀ (by positivity) ?_ hb (mass_ge hm n)
  exact (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 2 * (s+1) * scale n)).trans_eq (by ring)

theorem kernel_error (hm : 1 < m) (hu : ContinuousAt u (-offset m))
    (hb : ∀ y, |u y| ≤ B) (hε : 0 < ε) :
    ∃ D : ℝ, ∀ n, ∀ᵐ y ∂torusVolume m,
      ‖kernel n y * (u y - u (-offset m))‖ ≤ kernel n y * ε + scale n * D := by
  obtain ⟨r,hr,he⟩ := Metric.continuousAt_iff.mp hu ε hε
  obtain ⟨C,hC,hk⟩ := kernel_away hm hr
  have hB := (abs_nonneg _).trans (hb 0)
  refine ⟨C * (B+B),fun n => ?_⟩
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with y hy
  have hp := kernel_nonneg hm n y
  have hs := (scale_mem n).1
  rw [norm_mul,Real.norm_of_nonneg hp]
  rcases lt_or_ge (dist y (-offset m)) r with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (he h).le) hp
  rw [← mul_assoc (scale n)]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact mul_le_mul (hk n y hy h)
    ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _))) (norm_nonneg _) (by positivity)

end Shear.Green

end

end JabinWang
