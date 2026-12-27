import JabinWang.ExistenceWeak

/-!
# Weak compactness with a variable total mass

Uniform absolute continuity allows passage to arbitrary bounded
measurable coefficients. A vanishing mass is handled directly.
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {U : Ultrafilter ι} {p : ι → Ω → ℝ} {B : ℝ}

theorem weak_nonnegative (hp : ∀ i x, 0 ≤ p i x)
    (hm : ∀ i, Measurable (p i)) (hi : ∀ i, Integrable (p i) μ)
    (hb : ∀ᶠ i in (U : Filter ι), (∫ x, p i x ∂μ) ≤ B) (hs : SmallSets μ U p) :
    ∃ q : Ω → ℝ, Measurable q ∧ (∀ x, 0 ≤ q x) ∧ Integrable q μ ∧ Weak μ U p q := by
  let m := fun i => ∫ x, p i x ∂μ
  have hn (i) : 0 ≤ m i := integral_nonneg (hp i)
  have hc : ∀ᶠ i in (U : Filter ι), m i ∈ Icc 0 B := hb.mono fun i h => ⟨hn i, h⟩
  obtain ⟨a, ha, hl⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map m) hc
  have ht : Tendsto m (U : Filter ι) (𝓝 a) := hl
  rcases ha.1.eq_or_lt with he | hpos
  · subst a
    refine ⟨0, measurable_const, fun _ => le_rfl, integrable_zero _ _ _, weak_of_bounded ?_⟩
    rintro φ _ ⟨C, hC⟩
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    have ht' : Tendsto (fun i => m i * C) (U : Filter ι) (𝓝 0) := by
      simpa using ht.mul_const C
    have hneg : Tendsto (fun i => -(m i * C)) (U : Filter ι) (𝓝 0) := by simpa using ht'.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg ht'
      (fun i => (abs_le.mp (pairing_bound (hp i) (hi i) hC)).1)
      (fun i => (abs_le.mp (pairing_bound (hp i) (hi i) hC)).2)
  let r := fun i x => p i x / m i
  have hm' : ∀ᶠ i in (U : Filter ι), a / 2 < m i := ht.eventually (lt_mem_nhds (half_lt_self hpos))
  have hone : ∀ᶠ i in (U : Filter ι), (∫ x, r i x ∂μ) = 1 := by
    filter_upwards [hm'] with i h
    unfold r
    rw [integral_div]
    exact div_self (lt_trans (half_pos hpos) h).ne'
  have hs' : SmallSets μ U r := by
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := hs (ε * (a / 2)) (mul_pos hε (half_pos hpos))
    refine ⟨δ, hδ, fun S hS hsmall => ?_⟩
    filter_upwards [hu S hS hsmall, hm'] with i hi' h
    unfold r
    rw [integral_div, div_le_iff₀ ((half_pos hpos).trans h)]
    exact hi'.trans (mul_le_mul_of_nonneg_left h.le hε.le)
  obtain ⟨q, hq, hq', hmass, hw⟩ := weak_probability
    (fun i x => div_nonneg (hp i x) (hn i)) (fun i => (hm i).div_const (m i)) hone hs'
  refine ⟨fun x => q x * a, hq.mul_const _, fun x => mul_nonneg (hq' x) hpos.le,
    (integrable_of_integral_eq_one hmass).mul_const a, fun g hg => ?_⟩
  have he : (∫ x, q x * a * g x ∂μ) = (∫ x, q x * g x ∂μ) * a := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_right_comm _ _ _)
  rw [he]
  refine ((hw g hg).mul ht).congr' ?_
  filter_upwards [hm'] with i h
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change p i x / m i * g x * m i = p i x * g x
  rw [mul_right_comm, div_mul_cancel₀ _ ((half_pos hpos).trans h).ne']

end JabinWang.Existence
