import JabinWang.InviscidIntegralLimit

/-!
# Bounded scalar coefficients in the transposed interaction
-/

namespace JabinWang

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RoughReference

open Inviscid

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {ν : Measure Y} {v w : ℕ → X → ℝ} {a b : X → ℝ}

/-- Uniform pointwise bounds, with almost-everywhere convergence
under the measure in which the coefficient will be tested. -/
structure BoundedLimit (μ : Measure X) (v : ℕ → X → ℝ) (a : X → ℝ) : Prop where
  measurable : ∀ n, Measurable (v n)
  bounded : ∃ C, ∀ n x, ‖v n x‖ ≤ C
  tendsto : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (a x))

namespace BoundedLimit

theorem fixed (ha : Measurable a) {C : ℝ} (hb : ∀ x, ‖a x‖ ≤ C) :
    BoundedLimit μ (fun _ => a) a :=
  ⟨fun _ => ha, ⟨_, fun _ => hb⟩, ae_of_all _ fun _ => tendsto_const_nhds⟩

theorem mul (h : BoundedLimit μ v a) (k : BoundedLimit μ w b) :
    BoundedLimit μ (fun n x => v n x * w n x) (fun x => a x * b x) := by
  obtain ⟨C, hc⟩ := h.bounded
  obtain ⟨D, hd⟩ := k.bounded
  refine ⟨fun n => (h.measurable n).mul (k.measurable n), ⟨C*D, fun n x => ?_⟩, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hc n x) (hd n x) (norm_nonneg _) ((norm_nonneg _).trans (hc n x))
  filter_upwards [h.tendsto, k.tendsto] with x hx hy
  exact hx.mul hy

theorem sub (h : BoundedLimit μ v a) (k : BoundedLimit μ w b) :
    BoundedLimit μ (fun n x => v n x - w n x) (fun x => a x - b x) := by
  obtain ⟨C, hc⟩ := h.bounded
  obtain ⟨D, hd⟩ := k.bounded
  refine ⟨fun n => (h.measurable n).sub (k.measurable n),
    ⟨C+D, fun n x => (norm_sub_le _ _).trans (add_le_add (hc n x) (hd n x))⟩, ?_⟩
  filter_upwards [h.tendsto, k.tendsto] with x hx hy
  exact hx.sub hy

theorem div_const (h : BoundedLimit μ v a) (D : ℝ) :
    BoundedLimit μ (fun n x => v n x / D) (fun x => a x / D) := by
  obtain ⟨C, hc⟩ := h.bounded
  refine ⟨fun n => (h.measurable n).div_const D, ⟨C / ‖D‖, fun n x => ?_⟩,
    h.tendsto.mono fun _ hx => hx.div_const D⟩
  rw [norm_div]
  exact div_le_div_of_nonneg_right (hc n x) (norm_nonneg _)

theorem sum {ι : Type*} [Fintype ι] {V : ι → ℕ → X → ℝ} {A : ι → X → ℝ}
    (h : ∀ i, BoundedLimit μ (V i) (A i)) :
    BoundedLimit μ (fun n x => ∑ i, V i n x) (fun x => ∑ i, A i x) := by
  choose C hc using fun i => (h i).bounded
  refine ⟨fun n => Finset.measurable_sum _ fun i _ => (h i).measurable n,
    ⟨∑ i, C i, fun n x => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => hc i n x)⟩, ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => (h i).tendsto)] with x hx
  exact tendsto_finset_sum _ fun i _ => hx i

theorem average [IsProbabilityMeasure ν] {V : ℕ → X × Y → ℝ} {A : X × Y → ℝ}
    (h : BoundedLimit (μ.prod ν) V A) :
    BoundedLimit μ (fun n x => ∫ y, V n (x,y) ∂ν) (fun x => ∫ y, A (x,y) ∂ν) := by
  obtain ⟨C, hc⟩ := h.bounded
  have hm (n) : Measurable (Function.uncurry (Function.curry (V n))) := h.measurable n
  refine ⟨fun n => (hm n).stronglyMeasurable.integral_prod_right.measurable,
    ⟨C, fun n x => ?_⟩, ?_⟩
  · simpa using norm_integral_le_of_norm_le_const (ae_of_all ν fun y => hc n (x,y))
  filter_upwards [Measure.ae_ae_of_ae_prod h.tendsto] with x hx
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((h.measurable n).comp ((measurable_const (a := x)).prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun y => hc n (x,y)) hx

theorem integral [IsFiniteMeasure μ] (h : BoundedLimit μ v a) : IntegralLimit μ v a := by
  obtain ⟨C, hc⟩ := h.bounded
  exact IntegralLimit.dominated (fun n => (h.measurable n).aestronglyMeasurable)
    (integrable_const C) (fun n => ae_of_all _ (hc n)) h.tendsto

theorem weight (h : BoundedLimit μ v a) (hb : Integrable b μ) :
    IntegralLimit μ (fun n x => b x * v n x) (fun x => b x * a x) := by
  obtain ⟨C, hc⟩ := h.bounded
  refine IntegralLimit.dominated (fun n => hb.aestronglyMeasurable.mul
    (h.measurable n).aestronglyMeasurable) (hb.norm.mul_const C)
    (fun n => ae_of_all _ fun x => ?_) (h.tendsto.mono fun _ hx => hx.const_mul _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hc n x) (norm_nonneg _)

end BoundedLimit

end RoughReference

end JabinWang
