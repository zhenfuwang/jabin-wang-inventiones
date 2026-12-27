import JabinWang.ExistenceConfiguration
import JabinWang.PairAction
import JabinWang.RelativePosition

/-!
# From a population to its weighted law on every prefix
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

theorem region_le (N d : ℕ) (hs : s ≤ T) : region N d s ≤ region N d T := by
  unfold region slab
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_mono (Set.prod_mono (Ioc_subset_Ioc_right hs) (Subset.refl _)) le_rfl

noncomputable def law (v : Population N d T) (s : ℝ) :=
  particleLaw (base N d) (fun t x => v.p (t,x)) s

variable (v : Population N d T)

theorem law_ac (s : ℝ) : RelativeAC (law v s) :=
  fun i l hil => relative_ae_particleLaw (fun t x => v.p (t,x)) s i l hil

theorem integral_law (s : ℝ) (g : SpaceTime N d → ℝ) :
    (∫ z, g z ∂law v s) = ∫ z, v.p z * g z ∂region N d s := by
  unfold law particleLaw
  rw [integral_withDensity_eq_integral_toReal_smul v.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (v.nonneg _), smul_eq_mul]

theorem integrable_law (s : ℝ) {g : SpaceTime N d → ℝ} :
    Integrable g (law v s) ↔ Integrable (fun z => v.p z * g z) (region N d s) := by
  unfold law particleLaw
  rw [integrable_withDensity_iff_integrable_smul' v.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (v.nonneg _), smul_eq_mul]

theorem integrable_law_top (hs : s ≤ T) {g : SpaceTime N d → ℝ}
    (hg : MemLp g ∞ (region N d s)) : Integrable g (law v s) :=
  (integrable_law v s).mpr ((v.mass.mono_measure (region_le N d hs)).mul_of_top_left hg)

end JabinWang.Existence
