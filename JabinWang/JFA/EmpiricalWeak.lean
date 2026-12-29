import JabinWang.JFA.Deviation
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak convergence in probability of the empirical measures

For every weak neighborhood of the reference measure the exceptional
probability is O(H_N + N⁻²). This is a statement in the topology of
probability measures, without symmetry or assumptions on couplings.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} {q : Z → ℝ}

/-- The reference measure as a point of the space of probability measures. -/
def Density.asProbability (hq : Density m q) : ProbabilityMeasure Z :=
  ⟨lawOfDensity m q,hq.probability⟩

/-- The value at N = 0 is supplied by the reference and is irrelevant to the limit. -/
def sampleLaw (ν : ProbabilityMeasure Z) (N : ℕ) (x : Fin N → Z) : ProbabilityMeasure Z :=
  if h : 0 < N then ⟨empiricalLaw x,empirical_probability h x⟩ else ν

theorem sampleLaw_coe (ν : ProbabilityMeasure Z) {N : ℕ} (hn : 0 < N) (x : Fin N → Z) :
    (sampleLaw ν N x : Measure Z) = empiricalLaw x := by
  rw [sampleLaw, dif_pos hn]
  rfl

theorem event_polynomial {n a H B : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hh : 0 ≤ H) (hb : 0 ≤ B) :
    (H + B / (n * exp (n * a))) / a ≤
      (a⁻¹ + B / a^2) * (H + 1 / n^2) := by
  have he : n * a ≤ exp (n * a) := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  calc
    _ ≤ (H + B / (n * (n * a))) / a := by
      exact div_le_div_of_nonneg_right (add_le_add le_rfl (div_le_div_of_nonneg_left
        hb (by positivity) (mul_le_mul_of_nonneg_left he hn.le))) ha.le
    _ = a⁻¹ * H + B / a^2 * (1 / n^2) := by field_simp
    _ ≤ _ := by
      rw [add_mul, mul_add, mul_add]
      exact add_le_add (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left (by positivity))

/-- A common bound for unit tests controls every weak neighborhood,
with constants allowed to depend on the neighborhood. -/
theorem weak_of_tests [TopologicalSpace Z] [OpensMeasurableSpace Z]
    {l : Filter (ProbabilityMeasure Z)} {u : ProbabilityMeasure Z}
    (hd : ∀ φ : Z → ℝ, Measurable φ → (∀ z, |φ z| ≤ 1) → ∀ ε > 0,
      {ν : ProbabilityMeasure Z | |(∫ z, φ z ∂(ν : Measure Z)) -
        ∫ z, φ z ∂(u : Measure Z)| < ε} ∈ l) :
    l ≤ 𝓝 u := by
  rw [← tendsto_id']
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := ‖φ‖ + 1
  have hb : 0 < b := by unfold b; positivity
  have hm := φ.continuous.measurable
  have hφ : ∀ z, |φ z / b| ≤ 1 := by
    intro z
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul,← Real.norm_eq_abs]
    exact (φ.norm_coe_le_norm z).trans (le_add_of_nonneg_right zero_le_one)
  have ht := hd _ (hm.div_const b) hφ _ (div_pos hε hb)
  refine mem_of_superset ht ?_
  intro ν hν
  simp only [mem_setOf_eq, integral_div, ← sub_div, abs_div, abs_of_pos hb,
    div_lt_div_iff_of_pos_right hb] at hν
  exact (Real.dist_eq _ _).trans_lt hν

theorem tail_polynomial {n a H K : ℝ} (hn : 0 < n) (ha : 0 < a) (hh : H ≤ K) (hk : 0 ≤ K) :
    (H + √2 / (n * exp (n * a))) / a ≤
      (a⁻¹ + √2 / a^2) * (K + 1 / n^2) := by
  refine le_trans ?_ (event_polynomial hn ha hk (Real.sqrt_nonneg 2))
  exact div_le_div_of_nonneg_right (add_le_add hh le_rfl) ha.le

variable [SigmaFinite m] {P : ∀ N : ℕ, (Fin N → Z) → ℝ} {H : ℕ → ℝ≥0∞}

def empiricalRate (H : ℕ → ℝ≥0∞) (N : ℕ) := (H N).toReal + 1 / (N : ℝ)^2

theorem empiricalRate_limit (h : Tendsto H atTop (𝓝 0)) :
    Tendsto (empiricalRate H) atTop (𝓝 0) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have h2 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).tendsto_atTop_zero
  simpa only [empiricalRate,Function.comp_def,ENNReal.toReal_zero,zero_add] using h1.add h2

theorem empiricalRate_summable (h : ∑' n, H n ≠ ∞) :
    Summable (fun n => |empiricalRate H n|) := by
  have hi := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  exact ((ENNReal.summable_toReal h).add hi).abs

variable (hp : ∀ᶠ N in atTop, Density (iid m N) (P N))
  (hq : Density m q) (h : Tendsto H atTop (𝓝 0))
  (hkl : ∀ᶠ N in atTop, particleKL m (P N) q ≤ H N)

include hp hq h hkl

theorem sample_deviation {φ : Z → ℝ} (hφ : Measurable φ) (hb : ∀ z, |φ z| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    {ν : ProbabilityMeasure Z | |(∫ z, φ z ∂(ν : Measure Z)) -
      ∫ z, φ z ∂lawOfDensity m q| < ε} ∈
        deviation (fun N => lawOfDensity (iid m N) (P N))
          (sampleLaw hq.asProbability) (empiricalRate H) := by
  let a := ε ^ 2 / 8
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a⁻¹ + √2 / a ^ 2,by positivity,?_⟩
  filter_upwards [hp,hkl,eventually_gt_atTop 0,
    h.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with N hN hu hn hf
  have ht := empirical_tail hn hN hq (hu.trans_lt hf).ne hφ hb hε
  simp only [sampleLaw_coe _ hn,not_lt]
  refine ht.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (tail_polynomial (Nat.cast_pos.mpr hn) ha
    (ENNReal.toReal_mono hf.ne hu) ENNReal.toReal_nonneg)

variable [TopologicalSpace Z] [OpensMeasurableSpace Z]

/-- All weak neighborhoods have the same order of exceptional probability.
The implicit constant may depend on the neighborhood. -/
theorem empirical_weak :
    deviation (fun N => lawOfDensity (iid m N) (P N))
      (sampleLaw hq.asProbability) (empiricalRate H) ≤ 𝓝 hq.asProbability := by
  exact weak_of_tests fun _ hm hb _ hε => sample_deviation hp hq h hkl hm hb hε

/-- At each fixed time this implies weak convergence in probability. -/
theorem empirical_probability_limit {s : Set (ProbabilityMeasure Z)}
    (hs : s ∈ 𝓝 hq.asProbability) :
    Tendsto (fun N => lawOfDensity (iid m N) (P N)
      {x | sampleLaw hq.asProbability N x ∉ s}) atTop (𝓝 0) :=
  deviation_probability (empirical_weak hp hq h hkl hs) (empiricalRate_limit h)

end
end JabinWang.JFA
