import JabinWang.ShearBarrierWeighted
import JabinWang.InfinitesimalDomination
import JabinWang.ShearFormThreshold

/-!
# Failure of infinitesimal form boundedness at the Hardy exponent
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

variable {m : ℕ} {a b r s t δ C : ℝ} {g u : Cell m → ℝ}

/-- An infinitesimal bound would control the weighted integral by the
unweighted one for the entire family of regularized barriers. -/
theorem absorb_barriers (hm : 2 < m) (hs : 0 ≤ s)
    (h : InfinitesimalForm (power (m := m) 2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 < δ →
      (∫ y, power 2 y * barrier δ s y ^ 2 ∂torusVolume m) ≤
        D * (∫ y, barrier δ s y ^ 2 ∂torusVolume m) := by
  let A := m * (s * gradientFactor m)^2
  have ha : 0 ≤ A := by unfold A; positivity
  let ε := (1/2) / (A+1)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * A ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨B,hB,hb⟩ := h.test ε hε
  refine ⟨2 * (ε+B),by positivity,fun δ hδ => ?_⟩
  have ht := hb _ (barrier_test m hδ s)
  simp only [abs_of_nonneg (power_nonneg _ _)] at ht
  let I := ∫ y, power 2 y * barrier δ s y ^ 2 ∂torusVolume m
  have hi : 0 ≤ I := integral_nonneg fun y => mul_nonneg (power_nonneg _ _) (sq_nonneg _)
  have hu := ht.trans (add_le_add (mul_le_mul_of_nonneg_left (weighted_cost hm hδ hs) hε.le)
    le_rfl)
  have hv := mul_le_mul_of_nonneg_right he hi
  unfold I A at hv
  linarith only [hu,hv]

/-- A uniform estimate at the limiting exponent would make the
nonintegrable power of order m integrable. -/
theorem inverseSquare_not_infinitesimal (hm : 2 < m) :
    ¬ InfinitesimalForm (power (m := m) 2) := by
  intro h
  have hm' : (2:ℝ) < m := by exact_mod_cast hm
  have hm₀ : 0 < m := by omega
  let s := ((m:ℝ) - 2) / 4
  have hs : 0 ≤ s := by unfold s; linarith
  obtain ⟨D,hD,hb⟩ := absorb_barriers hm hs h
  have ht := barrier_fatou hm₀ (by positivity : 0 ≤ 2*s) measurable_id (radius_regular hm₀)
    (power_measurable m 2) (ae_of_all _ (power_nonneg _))
    (B := D * mass m (2*(2*s)))
  have hw : Integrable (power (m := m) m) (torusVolume m) := by
    have he : 2*(2*s) + 2 = (m:ℝ) := by unfold s; ring
    rw [← he]
    apply Integrable.congr _ (power_add hm₀ _ _)
    refine (ht fun δ hδ => ?_).1
    have hm'' := barrier_mass hδ.1 (by positivity : 0 ≤ 2*s)
      (by linarith : 2*(2*s) < m)
    simp only [abs_of_pos (barrier_pos hδ.1 _ _)] at hm''
    have hh := hb δ hδ.1
    simp only [barrier_sq hδ.1] at hh
    exact ⟨(barrier_test m hδ.1 _).integrable_mul_right (power_integrable hm₀ hm'),
      hh.trans (mul_le_mul_of_nonneg_left hm'' hD)⟩
  exact lt_irrefl (m:ℝ) ((power_integrable_iff hm₀).mp hw)

end Shear

end

end JabinWang
