import JabinWang.JFA.JointTraces

/-!
# A common probability path on the entire half-line

The limit has the exact initial representative. Every bounded
measurable spatial pairing converges uniformly on compact time
intervals, both before and after the discrete velocity step.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal

variable {J Y : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Y]
    {m : Measure Y} {G : Weighting m} {R : ℝ → Rule m J}
    {p : Y → ℝ} {hp : Density m p} {T t L : ℝ} {q : ℝ → Y → ℝ}

structure LimitPath (R : ℝ → Rule m J) (hp : Density m p) (q : ℝ → Y → ℝ)
    (T : ℝ) : Prop where
  initial : q 0 = p
  path : DensityPath m q T
  continuous : weakContinuous m q T
  left : weakUniform m (incoming R hp) q T
  right : weakUniform m (outgoing R hp) q T

theorem LimitPath.pre (h : LimitPath R hp q T) (ht : t ∈ Icc 0 T) :
    Weak m refinement (fun n => incoming R hp n t) (q t) :=
  fun f hf => (h.left f hf).tendsto_at ht

theorem LimitPath.post (h : LimitPath R hp q T) (ht : t ∈ Icc 0 T) :
    Weak m refinement (fun n => outgoing R hp n t) (q t) :=
  fun f hf => (h.right f hf).tendsto_at ht

theorem LimitPath.lower (h : LimitPath R hp q T) (s : SliceControl G R hp L T)
    (ht : t ∈ Icc 0 T) :
    Slice G (q t) (H m p) L ∧
      Lower refinement (fun n => H m (outgoing R hp n t)) (H m (q t)) :=
  slice_lower s.normalized (fun n => s.right n _ ht) (h.path.density t ht) (h.post ht)

theorem LimitPath.restrict (h : LimitPath R hp q T) (ht : t ≤ T) : LimitPath R hp q t :=
  ⟨h.initial,h.path.restrict ht,fun f hf => (h.continuous f hf).mono (Icc_subset_Icc_right ht),
    fun f hf => (h.left f hf).mono (Icc_subset_Icc_right ht),
    fun f hf => (h.right f hf).mono (Icc_subset_Icc_right ht)⟩

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
    {B : Boundary Y}

theorem compact_path (hi : B.Interior m)
    (s : ∀ T, 0 ≤ T → ∃ L, SliceControl G R hp L T)
    (ht : ∀ T, 0 ≤ T → TraceEstimates B R hp T) :
    ∃ q, ∀ T, 0 ≤ T → LimitPath R hp q T := by
  have exist (t : ℝ) : ∃ q : Y → ℝ, 0 ≤ t →
      Density m q ∧ Weak m refinement (fun n => incoming R hp n t) q := by
    by_cases h : 0 ≤ t
    · obtain ⟨L,hL⟩ := s t h
      obtain ⟨q,hq,hw,_⟩ := hL.limit_left (right_mem_Icc.mpr h)
      exact ⟨q,fun _ => ⟨hq.toDensity,hw⟩⟩
    exact ⟨p,fun he => (h he).elim⟩
  choose u hu using exist
  have hc (T : ℝ) (hT : 0 ≤ T) : weakContinuous m u T := by
    obtain ⟨L,hL⟩ := s T hT
    exact ((ht T hT).uniform (q := u) (fun t h => hu t h.1) hi hT hL).1
  obtain ⟨_,hz⟩ := s 0 le_rfl
  obtain ⟨r,hr,hn,he⟩ := joint_half_line hz.normalized (q := u)
    (fun t h => (hu t h).1) hc
  let q := fun t y => if t = 0 then p y else r t y
  have h0 : q 0 = p := funext fun _ => if_pos rfl
  have hm : Measurable (Function.uncurry q) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst (measurable_const (a := (0:ℝ))))
      (hp.measurable.comp measurable_snd) hr
  have hw (t : ℝ) (h : 0 ≤ t) : ConvergesAt R hp q t := by
    by_cases ht : t = 0
    · subst t; exact initial_converges R hp h0
    have h' : ConvergesAt R hp u t := hu t h
    refine h'.congr ?_ (hm.comp (measurable_const.prodMk measurable_id)) ?_
    · simpa only [q,if_neg ht] using he t h
    · simpa only [q,if_neg ht] using hn t
  refine ⟨q,fun T hT => ?_⟩
  obtain ⟨L,hL⟩ := s T hT
  obtain ⟨hc,hl,hr⟩ := (ht T hT).uniform (q := q) (fun t h => hw t h.1) hi hT hL
  exact ⟨h0,⟨hm,fun t h => (hw t h.1).1⟩,hc,hl,hr⟩

end
end JabinWang.JFA.Split
