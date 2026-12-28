import JabinWang.ShearBarrierVariation
import JabinWang.FormComparison

/-!
# Necessary power moments for quadratic form bounds
-/

namespace JabinWang
namespace Shear

open MeasureTheory Filter Real Waves Concentration
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

variable {m N : ℕ} {a b r T σ : ℝ}

variable {δ s t : ℝ}

variable {c : Cell m}

theorem barrier_sq (hδ : 0 < δ) (s : ℝ) (y : Cell m) :
    barrier δ s y ^ 2 = barrier δ (2 * s) y := by
  rw [barrier,barrier,← Real.rpow_mul_natCast (shifted_pos hδ y).le]
  push_cast
  ring_nf

theorem power_sq (a : ℝ) (y : Cell m) : power a y ^ 2 = power (2 * a) y := by
  rw [power,power,← Real.rpow_mul_natCast (radius_nonneg y)]
  push_cast
  ring_nf

theorem barrier_cost (hδ : 0 < δ) (hs : 0 ≤ s) (he : 4 * s + 2 < m) :
    EnergyTest.cost (barrier (m := m) δ s) ≤
      mass m (4 * s) + m * ((s * gradientFactor m) ^ 2 * mass m (4 * s + 2)) := by
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have ht := barrier_test m hδ s
  rw [EnergyTest.cost_eq ht]
  refine add_le_add ?_ ?_
  · have hb := barrier_mass hδ (by positivity : 0 ≤ 2 * s) (by linarith : 2 * (2 * s) < m)
    simp only [abs_of_pos (barrier_pos hδ _ _),show 2 * (2 * s) = 4 * s by ring] at hb
    simpa only [barrier_sq hδ] using hb
  have hb (j : Fin m) :
      (∫ y, (cellPartial j (barrier δ s) y) ^ 2 ∂torusVolume m) ≤
        (s * gradientFactor m) ^ 2 * mass m (4 * s + 2) := by
    rw [mass,← integral_const_mul]
    refine integral_mono_ae (EnergyTest.square_test (ht.partial j)).integrable
      ((power_integrable hm he).const_mul _) ?_
    filter_upwards [radius_regular hm] with y hy
    have hu := pow_le_pow_left₀ (norm_nonneg _) (barrier_partial_bound hδ hs j hy.1 hy.2) 2
    rwa [Real.norm_eq_abs,sq_abs,mul_pow,power_sq,show 2 * (2 * s + 1) = 4 * s + 2 by ring] at hu
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    using (Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j)

theorem form_moment {g : Cell m → ℝ} (hg : Measurable g) (h : FormMultiplier g)
    (hb : 0 ≤ b) (he : b + 2 < m) :
    Integrable (fun y => ‖g y‖ * power b y) (torusVolume m) := by
  let s := b / 4
  have hs : 0 ≤ s := by unfold s; positivity
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  obtain ⟨C,hC⟩ := h
  rw [show b = 2 * (2 * s) by unfold s; ring]
  refine (barrier_fatou hm (by positivity : 0 ≤ 2 * s) measurable_id (radius_regular hm) hg.norm
    (ae_of_all _ fun _ => norm_nonneg _)
    (B := C * (mass m (4 * s) + m * ((s * gradientFactor m) ^ 2 * mass m (4 * s + 2)))) ?_).1
  intro δ hδ
  have ht := barrier_test m hδ.1 s
  have hh := (hC.test _ ht).trans (mul_le_mul_of_nonneg_left
    (barrier_cost hδ.1 hs (by unfold s; linarith : 4 * s + 2 < m)) hC.nonneg)
  exact ⟨(barrier_test m hδ.1 _).integrable_mul_right hC.integrable.norm,
    by simpa only [barrier_sq hδ.1,Real.norm_eq_abs,id_eq] using hh⟩

end

end Shear

end JabinWang
