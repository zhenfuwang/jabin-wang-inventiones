import JabinWang.EntropyTestContinuity
import JabinWang.PeriodicEntropyTests

/-!
# Exceptional times and smooth tests on the joint torus

At exceptional times the relative entropy integral could initially be
infinite. First propagate the dual inequalities, then recover both
integrability and the bound from the dual formula.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology

variable {N d : ℕ} {p q : (Fin N → Cell d) → ℝ}

/-- Smooth periodic tests suffice to bound the full entropy, including
its integrability. The particle density is allowed to vanish. -/
theorem entropy_of_periodic_test_bound {b : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hmp : ∫ x, p x ∂Measure.pi (fun _ => torusVolume d) = 1)
    (hmq : ∫ x, q x ∂Measure.pi (fun _ => torusVolume d) = 1)
    (hpm : Measurable p) (hqm : Measurable q)
    (hbound : ∀ φ, JointPeriodicTest φ →
      entropyTest (Measure.pi fun _ => torusVolume d) p q φ ≤ b) :
    let m := Measure.pi (fun _ : Fin N => torusVolume d)
    Integrable (fun x => p x * Real.log (p x / q x)) m ∧
      (∫ x, p x * Real.log (p x / q x) ∂m) ≤ b := by
  refine entropy_of_test_bound (ae_of_all _ hp) (ae_of_all _ hq) hmp hmq hpm hqm ?_
  intro φ hφ hB
  obtain ⟨ψ, ht, ⟨C, hC⟩, hlim⟩ := exists_jointPeriodicTest_seq hφ hB
  exact le_of_tendsto (tendsto_entropyTest hmp hmq (fun n => (ht n).1.continuous.measurable)
    hC hlim) (Eventually.of_forall fun n => hbound _ (ht n))

/-- Weak continuity is required for the joint law. One-particle marginals
alone do not determine its entropy. -/
def JointTraceContinuous (ρ : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ) : Prop :=
  ∀ φ, JointPeriodicTest φ →
    ContinuousOn (fun s => ∫ x, ρ s x * φ x ∂Measure.pi (fun _ => torusVolume d)) (Icc 0 t)

variable {ρ : ℝ → (Fin N → Cell d) → ℝ} {r : ℝ → Cell d → ℝ} {t : ℝ}

/-- The trace hypotheses and the reference law on a closed interval. -/
structure EntropyTraces (ρ : ℝ → (Fin N → Cell d) → ℝ) (r : ℝ → Cell d → ℝ) (t : ℝ) : Prop where
  measurable : Measurable (Function.uncurry ρ)
  nonneg : ∀ s x, 0 ≤ ρ s x
  mass : ∀ s ∈ Icc 0 t, (∫ x, ρ s x ∂Measure.pi (fun _ => torusVolume d)) = 1
  reference : ∀ s ∈ Icc 0 t,
    (∀ y, 0 < r s y) ∧ Measurable (r s) ∧ (∫ y, r s y ∂torusVolume d) = 1
  continuous : JointTraceContinuous ρ t
  log_continuous : Continuous (fun z : ℝ × Cell d => Real.log (r z.1 z.2))
  log_bound : ∃ C, ∀ z : ℝ × Cell d, ‖Real.log (r z.1 z.2)‖ ≤ C

namespace EntropyTraces

variable (h : EntropyTraces ρ r t)
include h

theorem continuous_test {φ : (Fin N → Cell d) → ℝ} (hφ : JointPeriodicTest φ) :
    ContinuousOn (fun s => entropyTest (Measure.pi fun _ => torusVolume d)
      (ρ s) (productDensity N (r s)) φ) (Icc 0 t) := by
  obtain ⟨C, hb⟩ := h.log_bound
  exact ((h.continuous φ hφ).add continuousOn_const).sub
    (continuousOn_product_exp_test (torusVolume d)
      (fun s hs => ⟨(h.reference s hs).1, (h.reference s hs).2.1⟩)
      h.log_continuous hb hφ.1.continuous.measurable hφ.2.2)

private theorem pos {s : ℝ} (hs : s ∈ Icc 0 t) (x : Fin N → Cell d) :
    0 < productDensity N (r s) x :=
  Finset.prod_pos fun i _ => (h.reference s hs).1 (x i)

private theorem bound {s b : ℝ} (hN : 0 < N) (hs : s ∈ Icc 0 t)
    (hb : ∀ φ, JointPeriodicTest φ → entropyTest (Measure.pi fun _ => torusVolume d)
      (ρ s) (productDensity N (r s)) φ ≤ b * N) :
    Integrable (fun x => ρ s x * Real.log (ρ s x / productDensity N (r s) x))
      (Measure.pi fun _ => torusVolume d) ∧ particleEntropy (torusVolume d) (ρ s) (r s) ≤ b := by
  have hh := entropy_of_periodic_test_bound (h.nonneg s) (h.pos hs)
    (h.mass s hs) (integral_productDensity N (h.reference s hs).2.2)
    h.measurable.of_uncurry_left (measurable_productDensity N (h.reference s hs).2.1) hb
  exact ⟨hh.1, (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr hh.2⟩

private theorem test_le {s : ℝ} (hs : s ∈ Icc 0 t)
    (hi : Integrable (fun x => ρ s x * Real.log (ρ s x / productDensity N (r s) x))
      (Measure.pi fun _ => torusVolume d)) {φ : (Fin N → Cell d) → ℝ} (hφ : JointPeriodicTest φ) :
    entropyTest (Measure.pi fun _ => torusVolume d) (ρ s) (productDensity N (r s)) φ ≤
      ∫ x, ρ s x * Real.log (ρ s x / productDensity N (r s) x)
        ∂Measure.pi (fun _ => torusVolume d) :=
  entropyTest_le (ae_of_all _ (h.nonneg s)) (ae_of_all _ (h.pos hs)) (h.mass s hs)
    (integral_productDensity N (h.reference s hs).2.2) hi hφ.1.continuous.measurable hφ.2.2

/-- Once the log ratios are integrable, the normalized entropy curve
is lower semicontinuous for weakly continuous joint traces. -/
theorem lowerSemicontinuousOn (hN : 0 < N)
    (hi : ∀ s ∈ Icc 0 t, Integrable (fun x => ρ s x * Real.log (ρ s x / productDensity N (r s) x))
      (Measure.pi fun _ => torusVolume d)) :
    LowerSemicontinuousOn (fun s => particleEntropy (torusVolume d) (ρ s) (r s)) (Icc 0 t) := by
  intro s hs b hb
  have hgt : ∃ φ, JointPeriodicTest φ ∧ b * N <
      entropyTest (Measure.pi fun _ => torusVolume d) (ρ s) (productDensity N (r s)) φ := by
    by_contra! hle
    exact hb.not_ge (h.bound hN hs hle).2
  obtain ⟨φ, hφ, hgt⟩ := hgt
  filter_upwards [(h.continuous_test hφ s hs).eventually (lt_mem_nhds hgt),
    self_mem_nhdsWithin] with q hq hqt
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hN)).mpr (hq.trans_le (h.test_le hqt (hi q hqt) hφ))

/-- An almost-everywhere upper bound with a continuous right-hand side
extends to every trace, including the terminal time. No integrability
of the log ratio at exceptional times is assumed. -/
theorem extend {B : ℝ → ℝ} (hN : 0 < N) (ht : 0 < t) (hB : ContinuousOn B (Icc 0 t))
    (hi : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (fun x => ρ s x * Real.log (ρ s x)) (Measure.pi fun _ => torusVolume d))
    (hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), particleEntropy (torusVolume d) (ρ s) (r s) ≤ B s) :
    ∀ s ∈ Icc 0 t, Integrable (fun x => ρ s x * Real.log (ρ s x / productDensity N (r s) x))
      (Measure.pi fun _ => torusVolume d) ∧ particleEntropy (torusVolume d) (ρ s) (r s) ≤ B s := by
  obtain ⟨C, hb⟩ := h.log_bound
  intro s hs
  refine h.bound hN hs fun φ hφ => le_of_ae_le_Icc ht
    (h.continuous_test hφ).lowerSemicontinuousOn (hB.mul continuousOn_const) ?_ s hs
  filter_upwards [ae_restrict_mem measurableSet_Icc, hi, hae] with q hq hfin hle
  have hratio := integrable_product_log_ratio (h.nonneg q) (h.mass q hq) hfin
    (h.reference q hq).1 (h.reference q hq).2.1 (fun y => hb (q, y))
  exact (h.test_le hq hratio hφ).trans ((div_le_iff₀ (Nat.cast_pos.mpr hN)).mp hle)

end EntropyTraces
end JabinWang
