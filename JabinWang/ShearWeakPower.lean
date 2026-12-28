import JabinWang.ShearWeakEndpoint

/-!
# Sharp distinction between weak and strong speed exponents
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {m : ℕ} {a q B : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {g : Cell m → ℝ}

theorem WeakTail.memLp_below {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {u : X → ℝ} {p : ℝ} (h : WeakTail μ p u B)
    (hq : 0 < q) (hp : q < p) : MemLp u (ENNReal.ofReal q) μ := by
  rw [← integrable_norm_rpow_iff h.measurable.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hq.le]
  exact (h.power hq).integrable ((one_lt_div hq).mpr hp)

theorem WeakTail.of_domination {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u v : X → ℝ} (h : WeakTail μ q u B) (hm : Measurable v)
    (he : ∀ x, |v x| ≤ |u x|) : WeakTail μ q v B := by
  refine ⟨h.pos,hm,fun t ht => ?_⟩
  exact (measureReal_mono (fun x hx => le_trans hx (he x))).trans (h.tail t ht)

namespace Shear

theorem power_weak_iff (hm : 0 < m) (ha : 0 < a) (hq : 0 < q) :
    (∃ B, WeakTail (torusVolume m) q (power a) B) ↔ a * q ≤ m := by
  constructor
  · rintro ⟨B,h⟩
    by_contra! he
    exact (power_endpoint hm ha).2
      (h.memLp_below (by positivity) ((div_lt_iff₀' ha).mpr he))
  exact fun h => ⟨_,(power_weak hm ha).lower hq.le ((le_div_iff₀' ha).mpr h)⟩

theorem field_mem_iff (he : Orthonormal ℝ e) (hg : Measurable g) {p : ℝ≥0∞}
    (hm : StronglyMeasurable (field e g)) :
    MemLp (field e g) p (torusVolume (m+1)) ↔ MemLp g p (torusVolume m) := by
  have hp := transverse_preserving m
  rw [← hp.map_eq,memLp_map_measure_iff hg.aestronglyMeasurable hp.measurable.aemeasurable]
  exact ⟨fun hi => hi.of_le (hg.comp hp.measurable).aestronglyMeasurable
    (ae_of_all _ fun x => (norm_field he g x).symm.le),
    fun hi => hi.of_le hm.aestronglyMeasurable (ae_of_all _ fun x => (norm_field he g x).le)⟩

end Shear

end JabinWang
