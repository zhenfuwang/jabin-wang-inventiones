import JabinWang.InteriorTime
import JabinWang.EntropyStep

/-!
# Tests with a common compact time support

Time zero is allowed in the support of the test. Once the interval
contains this support, the time integral and the weighted particle
integral are unchanged by extending the upper endpoint.
-/

namespace JabinWang
open MeasureTheory Set

variable {X : Type*} {φ : ℝ × X → ℝ} {η : ℝ → ℝ} {s t : ℝ}

/-- One compact subset of the open half-line contains all the temporal
supports, independently of the spatial point. -/
def CompactTime (t : ℝ) (φ : ℝ × X → ℝ) : Prop :=
  ∃ A : Set ℝ, IsCompact A ∧ A ⊆ Iio t ∧ ∀ s ∉ A, ∀ x, φ (s, x) = 0

theorem EarlyTest.product (h : EarlyTest t η) (φ : ℝ × X → ℝ) :
    CompactTime t (fun z => φ z * η z.1) := by
  refine ⟨tsupport η, h.compact, h.before, fun s hs x => ?_⟩
  simp only [image_eq_zero_of_notMem_tsupport hs, mul_zero]

theorem CompactTime.terminal (h : CompactTime t φ) (x : X) : φ (t, x) = 0 := by
  obtain ⟨_, _, hs, hz⟩ := h
  exact hz _ (fun ht => (lt_irrefl t) (hs ht)) x

theorem CompactTime.cut (h : CompactTime t φ) (ht : 0 < t) :
    ∃ s ∈ Ioo 0 t, ∀ q, s < q → ∀ x, φ (q, x) = 0 := by
  obtain ⟨A, ha, hs, hz⟩ := h
  obtain ⟨a, hmem, hmax⟩ := (ha.insert 0).exists_isMaxOn (insert_nonempty _ _)
    (continuousOn_id (s := insert 0 A))
  have h0 : 0 ≤ a := hmax (mem_insert _ _)
  have hat : a < t := (insert_subset_iff.mpr ⟨ht, hs⟩ : insert 0 A ⊆ Iio t) hmem
  obtain ⟨u, hau, hut⟩ := exists_between hat
  exact ⟨u, ⟨h0.trans_lt hau, hut⟩, fun q hq =>
    hz q (fun ha' => (hau.trans hq).not_ge (hmax (mem_insert_of_mem _ ha')))⟩

theorem time_restrict (hst : s ≤ t) :
    (volume.restrict (Ioc (0 : ℝ) t)).restrict (Iic s) = volume.restrict (Ioc 0 s) := by
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext u
  exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hst⟩⟩

theorem integral_time_extend {g : ℝ → ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : ∀ q, s < q → g q = 0) :
    (∫ q in (0 : ℝ)..s, g q) = ∫ q in (0 : ℝ)..t, g q := by
  rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le (hs.trans hst),
    ← time_restrict hst]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => hz q (not_le.mp hq)

theorem integrable_time_extend {g : ℝ → ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hz : ∀ q, s < q → g q = 0) (hi : IntervalIntegrable g volume 0 s) :
    IntervalIntegrable g volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs, IntegrableOn, ← time_restrict hst] at hi
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans hst)]
  exact (integrableOn_iff_integrable_of_support_subset
    (show Function.support g ⊆ Iic s from fun q hq => le_of_not_gt fun h => hq (hz q h))).mp hi

variable [MeasurableSpace X] {m : Measure X} [SigmaFinite m] {ρ : ℝ → X → ℝ}

theorem particleLaw_restrict_time (hst : s ≤ t) :
    (particleLaw m ρ t).restrict (Iic s ×ˢ univ) = particleLaw m ρ s := by
  unfold particleLaw
  rw [restrict_withDensity (measurableSet_Iic.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ, time_restrict hst]

theorem integral_particleLaw_extend {g : ℝ × X → ℝ} (hst : s ≤ t)
    (hz : ∀ z, s < z.1 → g z = 0) :
    (∫ z, g z ∂particleLaw m ρ s) = ∫ z, g z ∂particleLaw m ρ t := by
  rw [← particleLaw_restrict_time hst]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => hz z (lt_of_not_ge
    (fun hz => h ⟨hz, trivial⟩))

theorem integrable_particleLaw_extend {g : ℝ × X → ℝ} (hst : s ≤ t)
    (hz : ∀ z, s < z.1 → g z = 0) (hi : Integrable g (particleLaw m ρ s)) :
    Integrable g (particleLaw m ρ t) := by
  rw [← particleLaw_restrict_time hst] at hi
  exact (integrableOn_iff_integrable_of_support_subset
    (show Function.support g ⊆ Iic s ×ˢ univ from
      fun z h => ⟨le_of_not_gt fun ht => h (hz z ht), trivial⟩)).mp hi

end JabinWang
