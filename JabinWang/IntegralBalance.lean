import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Absolute continuity of a scalar integral balance

For disjoint subintervals the sum of the increments in absolute value
is bounded by the integral of the absolute rate on their union. This
also handles coincident endpoints and either orientation of each pair.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- A time primitive specified at every time on a closed interval. -/
structure IntegralBalance (a g : ℝ → ℝ) (t : ℝ) : Prop where
  integrable : IntervalIntegrable g volume 0 t
  increment : ∀ s ∈ Icc 0 t, a s - a 0 = ∫ u in (0 : ℝ)..s, g u

namespace IntegralBalance

variable {a g : ℝ → ℝ} {t : ℝ}

theorem sub (h : IntegralBalance a g t) {s u : ℝ} (hs : s ∈ Icc 0 t) (hu : u ∈ Icc 0 t) :
    a s - a u = ∫ r in u..s, g r := by
  have hi (v) (hv : v ∈ Icc 0 t) : IntervalIntegrable g volume 0 v :=
    h.integrable.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hv))
  rw [← intervalIntegral.integral_interval_sub_left (hi s hs) (hi u hu),
    ← h.increment s hs, ← h.increment u hu, sub_sub_sub_cancel_right]

private theorem vol (s u : ℝ) : volume (uIoc s u) = ENNReal.ofReal (dist s u) := by
  rw [Real.dist_eq]
  rcases le_total s u with h | h
  · rw [uIoc_of_le h, Real.volume_Ioc, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  rw [uIoc_of_ge h, Real.volume_Ioc, abs_of_nonneg (sub_nonneg.mpr h)]

theorem ac (h : IntegralBalance a g t) (ht : 0 ≤ t) :
    AbsolutelyContinuousOnInterval a 0 t := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  let μ := (volume : Measure ℝ).restrict (uIoc 0 t)
  have hg : Integrable g μ := intervalIntegrable_iff.mp h.integrable
  obtain ⟨δ, hδ, hd⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg.hasFiniteIntegral.ne
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨r, _, hr, hrd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  refine ⟨r, ENNReal.ofReal_pos.mp hr, ?_⟩
  intro E hE hlen
  let I (i : ℕ) := uIoc (E.2 i).1 (E.2 i).2
  let J := Finset.range E.1
  have hm : ∀ i ∈ J, MeasurableSet (I i) := fun _ _ => measurableSet_uIoc
  have hdis : (J : Set ℕ).PairwiseDisjoint I := hE.2
  have hv : volume (⋃ i ∈ J, I i) < δ := by
    rw [measure_biUnion_finset hdis hm]
    simp only [I, vol, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    exact (ENNReal.ofReal_le_ofReal hlen.le).trans_lt hrd
  have hsmall := hd _ (lt_of_le_of_lt (Measure.restrict_le_self _) hv)
  rw [lintegral_biUnion_finset hdis hm] at hsmall
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) hsmall
  obtain ⟨hx, hy⟩ := hE.1 i hi
  have hsub := uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hx hy)
  have hi' : IntegrableOn g (I i) volume := (intervalIntegrable_iff.mp h.integrable).mono_set hsub
  rw [uIcc_of_le ht] at hx hy
  rw [dist_comm, dist_eq_norm, h.sub hy hx]
  unfold μ
  rw [Measure.restrict_restrict_of_subset hsub, ← ofReal_integral_norm_eq_lintegral_enorm hi']
  exact ENNReal.ofReal_le_ofReal intervalIntegral.norm_integral_le_integral_norm_uIoc

theorem ae_derivative (h : IntegralBalance a g t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt a (g s) s := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae h.integrable.ae_hasDerivAt_integral] with s hs hd
  have hi := hd (Icc_subset_uIcc (Ioo_subset_Icc_self hs)) 0 left_mem_uIcc
  refine (hi.add_const (a 0)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  exact (sub_eq_iff_eq_add.mp (h.increment u (Ioo_subset_Icc_self hu)))

end IntegralBalance
end JabinWang
