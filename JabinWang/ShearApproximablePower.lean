import JabinWang.ShearHardyEndpoint
import JabinWang.ShearWeakPower

/-!
# The exact range of approximation by bounded power potentials
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

variable {m : ℕ} {a b r s t δ C : ℝ} {g u : Cell m → ℝ}

theorem power_approximable_iff (hm : 0 < m) :
    FormApproximable (power (m := m) a) ↔ a < m ∧ a < 2 := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := (power_form_iff hm).mp h.multiplier
    refine ⟨ha,hb.lt_of_ne ?_⟩
    rintro rfl
    exact inverseSquare_not_infinitesimal (by exact_mod_cast ha) h.infinitesimal
  rintro ⟨ha,hb⟩
  rcases le_or_gt m 1 with hd|hd
  · exact FormApproximable.low_dimension hd (power_measurable _ _) (power_periodic _)
      (power_integrable hm ha)
  have hd' : (1:ℝ) < m := by exact_mod_cast hd
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hex : ∃ r : ℝ, 1 < r ∧ (m:ℝ)/2 ≤ r ∧ a*r < m := by
    rcases le_or_gt a 0 with h|h
    · exact ⟨m,hd',by linarith,lt_of_le_of_lt
        (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg m)) (Nat.cast_pos.mpr hm)⟩
    have hh : (m:ℝ) / 2 < m / a := div_lt_div_of_pos_left (Nat.cast_pos.mpr hm) h hb
    obtain ⟨r,hr,he⟩ := exists_between hh
    exact ⟨r,by linarith,hr.le,(lt_div_iff₀' h).mp he⟩
  obtain ⟨r,hr,he,hg⟩ := hex
  exact FormApproximable.of_memLp hd hr he (power_measurable _ _) (power_periodic _)
    ((power_mem_iff hm (zero_lt_one.trans hr)).mpr hg)

theorem power_infinitesimal_iff (hm : 0 < m) :
    InfinitesimalForm (power (m := m) a) ↔ a < m ∧ a < 2 := by
  rw [← formApproximable_iff_infinitesimal (power_measurable _ _) (power_periodic _),
    power_approximable_iff hm]

/-- The same strict range holds for any measurable profile comparable
to a power up to bounded terms, with no smoothness assumption. -/
theorem infinitesimal_iff (hm : 0 < m) (hg : Measurable g) (hu : Controlled g a)
    (hl : Dominates g a) : InfinitesimalForm g ↔ a < m ∧ a < 2 := by
  rw [← power_infinitesimal_iff hm]
  constructor
  · intro h
    obtain ⟨C,hC⟩ := hl
    refine h.dominated (power_measurable _ _) (D := C) ?_
    simpa only [Real.norm_of_nonneg (power_nonneg _ _)] using hC
  intro h
  obtain ⟨C,hC⟩ := hu
  refine h.dominated hg (D := C) ?_
  simpa only [Real.norm_of_nonneg (power_nonneg _ _)] using hC

theorem approximable_iff (hm : 0 < m) (hg : Measurable g)
    (hp : ∀ b : Fin m → ℤ, Function.Periodic g (fun i => (b i : ℝ)))
    (hu : Controlled g a) (hl : Dominates g a) :
    FormApproximable g ↔ a < m ∧ a < 2 :=
  (formApproximable_iff_infinitesimal hg hp).trans (infinitesimal_iff hm hg hu hl)

end Shear

end

end JabinWang
