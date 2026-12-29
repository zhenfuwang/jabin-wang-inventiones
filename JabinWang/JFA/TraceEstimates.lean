import JabinWang.JFA.MovingTraces

/-!
# Time estimates used in the compactness argument

Only differences of smooth compact spatial pairings are controlled
at this stage. The constants may depend on the test and the horizon.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal

theorem root_mesh_limit :
    Tendsto (fun n => Real.sqrt (mesh n)) (refinement : Filter ℕ) (𝓝 0) := by
  simpa only [Real.sqrt_zero] using mesh_limit.sqrt

variable {Y J : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [Fintype J] [DecidableEq J]
    {m : Measure Y} {B : Boundary Y} {p : Y → ℝ} {G : Weighting m}
    {R : ℝ → Rule m J} {hp : Density m p} {L T : ℝ} {q : ℝ → Y → ℝ}

structure TraceEstimates (B : Boundary Y) (R : ℝ → Rule m J) (hp : Density m p)
    (T : ℝ) : Prop where
  times : ∀ φ, Static B φ → ∃ C : ℝ, ∀ n s, s ∈ Icc 0 T → ∀ t ∈ Icc 0 T,
    dist (observe m (incoming R hp n s) φ) (observe m (incoming R hp n t) φ) ≤
      C * (dist s t + mesh n)
  step : ∀ φ, Static B φ → ∃ C : ℝ, ∀ n t, t ∈ Icc 0 T →
    dist (observe m (incoming R hp n t) φ) (observe m (outgoing R hp n t) φ) ≤
      C * Real.sqrt (mesh n)

def ConvergesAt (R : ℝ → Rule m J) (hp : Density m p) (q : ℝ → Y → ℝ) (t : ℝ) :=
  Density m (q t) ∧ Weak m refinement (fun n => incoming R hp n t) (q t)

namespace TraceEstimates
variable (h : TraceEstimates B R hp T)
    (hw : ∀ t ∈ Icc 0 T, ConvergesAt R hp q t) [BorelSpace Y]
include h hw

theorem continuous (φ : Y → ℝ) (hφ : Static B φ) :
    ContinuousOn (fun t => observe m (q t) φ) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := h.times _ hφ
  have he (s) (hs : s ∈ Icc 0 T) (t) (ht : t ∈ Icc 0 T) :
      dist (observe m (q s) φ) (observe m (q t) φ) ≤ C * dist s t := by
    have hl := ((hw s hs).2 φ hφ.top).dist ((hw t ht).2 φ hφ.top)
    have hr := (mesh_limit.const_add (dist s t)).const_mul C
    rw [add_zero] at hr
    exact le_of_tendsto_of_tendsto' hl hr (fun n => hC n s hs t ht)
  intro t ht
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_mem_nhdsWithin).mono fun s hs => he s hs t ht)
  simpa using (((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Icc 0 T) (continuous_id.tendsto t)).dist (tendsto_const_nhds (x := t))).const_mul C)

theorem moving (s : ℕ → ℝ) (hs : ∀ n, s n ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hl : Tendsto s (refinement : Filter ℕ) (𝓝 t)) (φ : Y → ℝ) (hφ : Static B φ) :
    Tendsto (fun n => observe m (incoming R hp n (s n)) φ) (refinement : Filter ℕ)
      (𝓝 (observe m (q t) φ)) := by
  obtain ⟨C,hC⟩ := h.times _ hφ
  apply Tendsto.congr_dist (show Tendsto (fun n => observe m (incoming R hp n t) φ)
    (refinement : Filter ℕ) _ from (hw t ht).2 φ hφ.top)
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => hC n t ht _ (hs n)) ?_
  have hh := (((tendsto_const_nhds (x := t)).dist hl).add mesh_limit).const_mul C
  simpa using hh

variable [FiniteDimensional ℝ Y]
theorem uniform (hi : B.Interior m) (hT : 0 ≤ T) (s : SliceControl G R hp L T) :
    weakContinuous m q T ∧ weakUniform m (incoming R hp) q T ∧
      weakUniform m (outgoing R hp) q T := by
  have hs (t) (ht : t ∈ Icc 0 T) := (slice_lower s.normalized (fun n => s.left n t ht)
    (hw t ht).1 (hw t ht).2).1
  have hc := trace_continuous hi s.normalized hs (h.continuous hw)
  refine ⟨hc,trace_uniform hi s.normalized hT s.left (fun t ht => (hw t ht).1) hc (h.moving hw),
    trace_uniform hi s.normalized hT s.right (fun t ht => (hw t ht).1) hc ?_⟩
  intro u hu t ht hl φ hφ
  obtain ⟨C,hC⟩ := h.step φ hφ
  apply (h.moving hw u hu t ht hl φ hφ).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => hC n _ (hu n)) ?_
  simpa using root_mesh_limit.const_mul C

end TraceEstimates

end
end JabinWang.JFA.Split
