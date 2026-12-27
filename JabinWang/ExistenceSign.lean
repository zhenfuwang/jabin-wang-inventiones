import JabinWang.ExistenceTimeWeight
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Recovering a sign from continuous nonnegative tests
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open HasOuterApproxClosed

theorem set_nonpos_of_continuous {f : ℝ → ℝ} {m : Measure ℝ}
    (hf : Integrable f m)
    (ht : ∀ a : ℝ → ℝ, Continuous a → (∀ t, 0 ≤ a t) → (∫ t, f t * a t ∂m) ≤ 0)
    {K : Set ℝ} (hc : IsClosed K) : (∫ t in K, f t ∂m) ≤ 0 := by
  let g (n : ℕ) (t : ℝ) : ℝ := hc.apprSeq n t
  have hg (n) : Continuous (g n) := NNReal.continuous_coe.comp (hc.apprSeq n).continuous
  have hp (n t) : 0 ≤ g n t := NNReal.coe_nonneg _
  have hb (n t) : g n t ≤ 1 := apprSeq_apply_le_one hc n t
  rw [← integral_indicator hc.measurableSet]
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (F := fun n t => f t * g n t)
    (fun t => ‖f t‖) (fun n => hf.1.mul (hg n).aestronglyMeasurable) hf.norm ?_ ?_)
      (Eventually.of_forall fun n => ht _ (hg n) (hp n))
  · intro n
    refine ae_of_all _ fun t => ?_
    rw [norm_mul, Real.norm_eq_abs (g _ _), abs_of_nonneg (hp n t)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _ _)
  refine ae_of_all _ fun t => ?_
  have ht' := (tendsto_pi_nhds.mp (tendsto_apprSeq hc) t)
  have hlim := (NNReal.continuous_coe.tendsto _).comp ht'
  convert hlim.const_mul (f t) using 2
  by_cases hx : t ∈ K <;> simp [hx]

theorem ae_nonpos_of_continuous {f : ℝ → ℝ} {m : Measure ℝ} [IsFiniteMeasure m]
    (hf : Integrable f m)
    (ht : ∀ a : ℝ → ℝ, Continuous a → (∀ t, 0 ≤ a t) → (∫ t, f t * a t ∂m) ≤ 0) :
    ∀ᵐ t ∂m, f t ≤ 0 := by
  let v := hf.1.mk f
  have he : f =ᵐ[m] v := hf.1.ae_eq_mk
  have hm : Measurable v := hf.1.stronglyMeasurable_mk.measurable
  have hv : Integrable v m := hf.congr he
  suffices ∀ᵐ t ∂m, v t ≤ 0 by
    filter_upwards [this, he] with t ht' he' using he'.trans_le ht'
  rw [ae_iff]
  simp only [not_le]
  by_contra hn
  obtain ⟨K,hK,hc,hp⟩ := (measurableSet_lt measurable_const hm).exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) (pos_iff_ne_zero.mpr hn)
  have hi : (∫ t in K, v t ∂m) ≤ 0 := by
    rw [← integral_congr_ae (ae_restrict_of_ae he)]
    exact set_nonpos_of_continuous hf ht hc.isClosed
  have hnn : 0 ≤ᵐ[m.restrict K] v :=
    (ae_restrict_mem hc.measurableSet).mono fun t h => (show 0 < v t from hK h).le
  apply hi.not_gt
  rw [integral_pos_iff_support_of_nonneg_ae hnn hv.integrableOn]
  have hsub : K ⊆ Function.support v := fun t h => (show 0 < v t from hK h).ne'
  exact lt_of_lt_of_le (by rwa [Measure.restrict_apply_self]) (measure_mono hsub)

end JabinWang.Existence
