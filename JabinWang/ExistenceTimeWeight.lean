import JabinWang.ExistenceTruncation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A positive terminal weight for the entropy constraints

The integral of a nonnegative time test from the current time to
the horizon, shifted by a strictly positive constant, never vanishes.
Its derivative supplies the entropy density in the dual identity.
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {T s : ℝ}

noncomputable abbrev slab (μ : Measure Ω) (T : ℝ) :=
  (volume.restrict (Ioc 0 T)).prod μ

theorem slab_time (μ : Measure Ω) [SFinite μ] (T : ℝ) :
    ∀ᵐ z ∂slab μ T, z.1 ∈ Icc 0 T :=
  Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs)

theorem time_top (μ : Measure Ω) [SFinite μ] (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp (fun z => g z.1) ∞ (slab μ T) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  exact memLp_top_of_bound (hg.measurable.comp measurable_fst).aestronglyMeasurable C
    ((slab_time μ T).mono fun z hz => hC _ hz)

structure TimeWeight (T : ℝ) where
  a : ℝ → ℝ
  b : ℝ
  continuous : Continuous a
  nonneg : ∀ s ∈ Icc 0 T, 0 ≤ a s
  positive : 0 < b

namespace TimeWeight
variable (h k : TimeWeight T)

noncomputable def tail (s : ℝ) := h.b + ∫ r in s..T, h.a r

theorem terminal : h.tail T = h.b := by simp [tail]

theorem derivative (s : ℝ) : HasDerivAt h.tail (-h.a s) s :=
  (intervalIntegral.integral_hasDerivAt_left (h.continuous.intervalIntegrable s T)
    (h.continuous.stronglyMeasurableAtFilter _ _) h.continuous.continuousAt).const_add _

theorem tail_continuous : Continuous h.tail :=
  continuous_iff_continuousAt.mpr fun s => (h.derivative s).continuousAt

theorem tail_pos (hs : s ∈ Icc 0 T) : 0 < h.tail s := by
  unfold tail
  refine add_pos_of_pos_of_nonneg h.positive ?_
  rw [intervalIntegral.integral_of_le hs.2]
  exact setIntegral_nonneg measurableSet_Ioc fun r hr => h.nonneg r ⟨hs.1.trans hr.1.le, hr.2⟩

theorem weight (μ : Measure Ω) [SFinite μ] : Weight (slab μ T) (fun z => h.a z.1) :=
  ⟨h.continuous.measurable.comp measurable_fst, time_top μ T h.continuous,
    (slab_time μ T).mono fun z hz => h.nonneg z.1 hz⟩

theorem tail_weight (μ : Measure Ω) [SFinite μ] :
    Weight (slab μ T) (fun z => h.tail z.1) :=
  ⟨h.tail_continuous.measurable.comp measurable_fst, time_top μ T h.tail_continuous,
    (slab_time μ T).mono fun _ hz => (h.tail_pos hz).le⟩

noncomputable def add : TimeWeight T :=
  ⟨fun s => h.a s + k.a s, h.b + k.b, h.continuous.add k.continuous,
    fun _ hs => add_nonneg (h.nonneg _ hs) (k.nonneg _ hs), add_pos h.positive k.positive⟩

noncomputable def scale {c : ℝ} (hc : 0 < c) : TimeWeight T :=
  ⟨fun s => c * h.a s, c * h.b, continuous_const.mul h.continuous,
    fun _ hs => mul_nonneg hc.le (h.nonneg _ hs), mul_pos hc h.positive⟩

theorem tail_add (s : ℝ) : (h.add k).tail s = h.tail s + k.tail s := by
  simp only [tail, add]
  rw [intervalIntegral.integral_add (h.continuous.intervalIntegrable _ _)
    (k.continuous.intervalIntegrable _ _)]
  ring

theorem tail_scale {c : ℝ} (hc : 0 < c) (s : ℝ) : (h.scale hc).tail s = c * h.tail s := by
  simp only [tail, scale, intervalIntegral.integral_const_mul, mul_add]

noncomputable def constant (T : ℝ) {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) : TimeWeight T :=
  ⟨fun _ => c, b, continuous_const, fun _ _ => hc, hb⟩

theorem tail_constant {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (s : ℝ) :
    (constant T hc hb).tail s = b + (T - s) * c := by
  simp [tail, constant]

end TimeWeight

end JabinWang.Existence
