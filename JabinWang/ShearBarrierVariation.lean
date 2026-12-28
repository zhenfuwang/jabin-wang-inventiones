import JabinWang.ShearBarrierGradient
import JabinWang.ShearDensity
import JabinWang.TorusMultiplier

/-!
# Necessary inverse-distance moments for torus multipliers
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

theorem barrier_variation (hδ : 0 < δ) (hs : 0 ≤ s) (he : 2 * s + 1 < m) :
    testVariation (barrier (m := m) δ s) ≤
      m * (s * gradientFactor m * mass m (2 * s + 1)) := by
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have ht := barrier_test m hδ s
  have hb (i : Fin m) :
      (∫ y, ‖cellPartial i (barrier δ s) y‖ ∂torusVolume m) ≤
        s * gradientFactor m * mass m (2 * s + 1) := by
    rw [mass,← integral_const_mul]
    refine integral_mono_ae (ht.partial i).integrable.norm
      ((power_integrable hm he).const_mul _) ?_
    filter_upwards [radius_regular hm] with y hy
    exact barrier_partial_bound hδ hs i hy.1 hy.2
  simpa only [testVariation,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i)

theorem barrier_mass (hδ : 0 < δ) (hs : 0 ≤ s) (he : 2 * s < m) :
    (∫ y, |barrier δ s y| ∂torusVolume m) ≤ mass m (2 * s) := by
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  refine integral_mono_ae (barrier_test m hδ s).integrable.abs (power_integrable hm he) ?_
  filter_upwards [radius_regular hm] with y hy
  rw [abs_of_pos (barrier_pos hδ _ _)]
  exact barrier_le hδ.le hs hy.1 hy.2

/-- Every W¹,¹ multiplier has a finite pairing with each power of order
strictly below the transverse dimension minus one. -/
theorem multiplier_moment {g : Cell m → ℝ} (hg : Measurable g) (h : TorusMultiplier g)
    (hb : 0 ≤ b) (he : b + 1 < m) :
    Integrable (fun y => ‖g y‖ * power b y) (torusVolume m) := by
  let s := b / 2
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : 2 * s = b := by unfold s; ring
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  obtain ⟨C,hC,hc⟩ := h.absolute.bound
  rw [← hs']
  refine (barrier_fatou hm hs measurable_id (radius_regular hm) hg.norm
    (ae_of_all _ fun _ => norm_nonneg _)
    (B := C * (mass m (2 * s) + m * (s * gradientFactor m * mass m (2 * s + 1)))) ?_).1
  intro δ hδ
  have ht := barrier_test m hδ.1 s
  have hh := (hc _ ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add (barrier_mass hδ.1 hs (by linarith : 2 * s < m))
      (barrier_variation hδ.1 hs (by linarith : 2 * s + 1 < m))) hC)
  refine ⟨ht.integrable_mul_right h.integrable.norm,?_⟩
  simpa only [abs_mul,abs_abs,abs_of_pos (barrier_pos hδ.1 s _),Real.norm_eq_abs,id_eq] using hh

end

end Shear

end JabinWang
