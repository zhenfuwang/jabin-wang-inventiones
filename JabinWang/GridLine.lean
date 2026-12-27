import JabinWang.TestGradient
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Controlling a periodic test on each coordinate line

The one-dimensional fundamental theorem of calculus and averaging on
a unit interval control the test by its L¹ norm and the L¹ norms of its
partials. The same integrand works for every coordinate.
-/

namespace JabinWang
open Set MeasureTheory Real Finset
open scoped Interval

variable {d : ℕ} {φ : Cell d → ℝ}

noncomputable def gridCost (φ : Cell d → ℝ) (x : Cell d) :=
  |φ x| + ∑ j, ‖cellPartial j φ x‖

theorem gridCost_nonneg (φ : Cell d → ℝ) (x : Cell d) : 0 ≤ gridCost φ x :=
  add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

theorem PeriodicTest.gridCost_continuous (h : PeriodicTest φ) : Continuous (gridCost φ) :=
  h.1.continuous.abs.add (continuous_finset_sum _ fun j _ => (h.partial j).1.continuous.norm)

theorem PeriodicTest.gridCost_integrable (h : PeriodicTest φ) :
    Integrable (gridCost φ) (torusVolume d) :=
  h.integrable.abs.add (integrable_finset_sum _ fun j _ => (h.partial j).integrable.norm)

theorem PeriodicTest.gridCost_integral (h : PeriodicTest φ) :
    (∫ x, gridCost φ x ∂torusVolume d) =
      (∫ x, |φ x| ∂torusVolume d) + testVariation φ := by
  have hi (j : Fin d) (_ : j ∈ Finset.univ) := (h.partial j).integrable.norm
  rw [show gridCost φ = fun x => |φ x| + ∑ j, ‖cellPartial j φ x‖ from rfl,
    integral_add h.integrable.abs (integrable_finset_sum _ hi), integral_finset_sum _ hi]
  rfl

private theorem line_estimate {u v : ℝ → ℝ}
    (h : ∀ t, HasDerivAt u (v t) t) (hc : Continuous v)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    |u s| ≤ ∫ t in Ico (0 : ℝ) 1, |u t| + ‖v t‖ := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have hi := hc.norm.integrableOn_Icc (μ := volume) (a := 0) (b := 1)
  have hv : IntegrableOn (fun t => ‖v t‖) (Ioc 0 1) := hi.mono_set Ioc_subset_Icc_self
  let M := ∫ t in Ioc (0 : ℝ) 1, ‖v t‖
  have he (t) (ht : t ∈ Ioc (0 : ℝ) 1) : |u s| ≤ |u t| + M := by
    have hsub : Ι t s ⊆ Ioc (0 : ℝ) 1 :=
      Ioc_subset_Ioc (le_min ht.1.le hs.1) (max_le ht.2 hs.2.le)
    have hb : ‖u s - u t‖ ≤ M := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
        (hc.intervalIntegrable t s)]
      exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        (integral_mono_measure (Measure.restrict_mono_set _ hsub)
          (ae_of_all _ fun _ => norm_nonneg _) hv)
    rw [← norm_eq_abs, ← norm_eq_abs, add_comm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_right hb _)
  have hh := hu.abs.integrableOn_Icc (μ := volume) (a := 0) (b := 1)
  have ha : IntegrableOn (fun t => |u t|) (Ioc 0 1) := hh.mono_set Ioc_subset_Icc_self
  rw [restrict_Ico_eq_restrict_Ioc, integral_add ha hv]
  have hh' := integral_mono_ae (integrable_const |u s|) (ha.add (integrable_const M))
    ((ae_restrict_mem measurableSet_Ioc).mono he)
  rw [integral_add' ha (integrable_const M)] at hh'
  simpa [M, setIntegral_const, Measure.real] using hh'

theorem PeriodicTest.grid_line (h : PeriodicTest φ) (j : Fin d) {x : Cell d}
    (hx : x j ∈ Ico (0 : ℝ) 1) :
    |φ x| ≤ ∫ t in Ico (0 : ℝ) 1, gridCost φ (Function.update x j t) := by
  let X := Function.update x j
  have hc : Continuous X := (contDiff_update (𝕜 := ℝ) 1 x j).continuous
  have hd (t : ℝ) : HasDerivAt (fun s => φ (X s)) (cellPartial j φ (X t)) t :=
    (h.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x j t)
  have hv := (h.partial j).1.continuous.comp hc
  have he := line_estimate hd hv hx
  rw [show X (x j) = x from Function.update_eq_self _ _] at he
  refine he.trans (integral_mono ?_ ?_ fun t => ?_)
  · exact (((h.1.continuous.comp hc).abs.add hv.norm).integrableOn_Icc).mono_set Ico_subset_Icc_self
  · exact ((h.gridCost_continuous.comp hc).integrableOn_Icc).mono_set Ico_subset_Icc_self
  · exact add_le_add_left (single_le_sum (f := fun i => ‖cellPartial i φ (X t)‖)
      (fun _ _ => norm_nonneg _) (mem_univ j)) _

end JabinWang
