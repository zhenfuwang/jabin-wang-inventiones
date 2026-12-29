import JabinWang.JFA.MovingProfiles

/-!
# A continuous representative from compactness of both stages

The path is extended constantly beyond the endpoints. Its initial
value is the specified continuous representative, pointwise.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology

variable {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [IsLocallyFiniteMeasure m]
    {W : Y → Y} {L A T : ℝ} {p : Y → ℝ} {q : ℝ → Y → ℝ} {u : ℕ → ℝ → Y → ℝ}
    {B : Boundary Y}
variable {J : Type*} [Fintype J] [DecidableEq J]
    {R : ℝ → Rule m J} {hp : Density m p}

structure StrongPath (m : Measure Y) (R : ℝ → Rule m J) (hp : Density m p)
    (W : Y → Y) (L A : ℝ) (q : ℝ → Y → ℝ) (T : ℝ) : Prop extends LimitPath R hp q T where
  joint : Continuous (Function.uncurry q)
  regular : ∀ t, Regular m W L A (q t)
  localLimit : ∀ t ∈ Icc 0 T,
    StrongLimit m (fun n => incoming R hp n t) (refinement : Filter ℕ) (q t)
  before : UniformVariation m (incoming R hp) q T
  after : UniformVariation m (outgoing R hp) q T

theorem strong_path (hi : B.Interior m) (hw : Determines m W) (hT : 0 ≤ T)
    (h : TraceEstimates B R hp T) (hu : RegularFamily m W L A (incoming R hp) T)
    (hv : RegularFamily m W L A (outgoing R hp) T) :
    ∃ q, StrongPath m R hp W L A q T := by
  let c := fun t : ℝ => min T (max 0 t)
  have hc : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  have hc' (t : ℝ) : c t ∈ Icc 0 T := ⟨le_min hT (le_max_left _ _),min_le_left _ _⟩
  have he (t) (ht : t ∈ Icc 0 T) : c t = t := by
    unfold c
    rw [max_eq_right ht.1,min_eq_right ht.2]
  have hm (t : ℝ) : NoEscape m (fun n => incoming R hp n (c t)) := by
    intro ε hε
    obtain ⟨K,hK,hb⟩ := hu.tight ε hε
    exact ⟨K,hK,fun n => hb n _ (hc' t)⟩
  choose q hq hl using fun t => regular_compact refinement
    (fun n => hu.regular n _ (hc' t)) (hm t)
  have hl' (t) (ht : t ∈ Icc 0 T) :
      StrongLimit m (fun n => incoming R hp n t) (refinement : Filter ℕ) (q t) := by
    simpa only [he t ht] using hl t
  have hd (t) (ht : t ∈ Icc 0 T) : ConvergesAt R hp q t :=
    ⟨(hq t).toDensity,(hl' t ht).weak (fun n => (hu.regular n t ht).toDensity) (hq t).toDensity⟩
  have hcq (t) : q (c t) = q t := by
    funext y
    exact tendsto_nhds_unique ((hl' _ (hc' t)).pointwise y) ((hl t).pointwise y)
  have ht : RegularTrace m B W L A q := by
    refine ⟨hq,?_,fun φ hφ => ?_⟩
    · intro ε hε
      obtain ⟨K,hK,hb⟩ := hu.tight ε hε
      refine ⟨K,hK,fun t => ?_⟩
      have hg := (hl t).weak (fun n => (hu.regular n _ (hc' t)).toDensity) (hq t).toDensity
      exact le_of_tendsto' (hg.on_set hK.measurableSet.compl) fun n => hb n _ (hc' t)
    · simpa only [Function.comp_def,hcq] using (h.continuous hd _ hφ).comp_continuous hc hc'
  have h0 : q 0 = p := by
    funext y
    have h1 := (hl' 0 (left_mem_Icc.mpr hT)).pointwise y
    simp only [incoming,Rule.before_zero] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨hu',hlf⟩ := hu.uniform hi hw ht hT (h.moving hd)
  have hg : UniformVariation m (outgoing R hp) q T ∧ weakUniform m (outgoing R hp) q T := by
    refine hv.uniform hi hw ht hT ?_
    intro s hs t ht' hs' φ hφ
    obtain ⟨C,hC⟩ := h.step φ hφ
    apply (h.moving hd s hs t ht' hs' φ hφ).congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => hC n _ (hs n)) ?_
    simpa using root_mesh_limit.const_mul C
  have hj := ht.joint hi hw
  exact ⟨q,⟨⟨h0,⟨hj.measurable,fun t _ => (hq t).toDensity⟩,ht.weak hi hw T,hlf,hg.2⟩,
    hj,hq,hl',hu',hg.1⟩⟩


end
end JabinWang.JFA.Split
