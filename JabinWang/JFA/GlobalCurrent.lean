import JabinWang.JFA.CurrentLimit

/-!
# A single current and the entropy inequality on the half-line

Every finite interval sees the same current up to null sets. Lower
semicontinuity of the two costs gives the inequality at each endpoint
without first removing exceptional entropy times.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal
variable {J Y : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Y]
    {m : Measure Y} [SigmaFinite m] {R : ℝ → Rule m J} {p : Y → ℝ}
    {hp : Density m p} {G : Weighting m} {L T τ : ℝ} {q : ℝ → Y → ℝ}
    {w : J → ℝ × Y → ℝ}

theorem global_current (s : ∀ T, 0 ≤ T → ∃ L, SliceControl G R hp L T)
    (hτ : 0 ≤ τ) (hl : ∀ T, 0 ≤ T → LimitPath R hp q T) :
    ∃ w, ∀ T, 0 ≤ T → CurrentLimit R hp q τ w T := by
  have hex (T : ℝ) : ∃ w, 0 ≤ T → CurrentLimit R hp q τ w T := by
    by_cases hT : 0 ≤ T
    · obtain ⟨L,hL⟩ := s T hT
      obtain ⟨w,hw⟩ := current_limit hL hτ hT (hl T hT)
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun h => (hT h).elim⟩
  choose v hv using hex
  let w := fun j (z : ℝ × Y) => v (⌈z.1⌉₊ : ℕ) j z
  have hm (j) : Measurable (w j) :=
    paste_measurable (u := fun n => v (n:ℝ) j) fun n => (hv _ (by positivity)).measurable j
  refine ⟨w,fun T hT => (hv T hT).congr hm fun j => ?_⟩
  have he (n : ℕ) : ∀ᵐ z ∂cylinder m T, z.1 ∈ Icc 0 (n:ℝ) → v T j z = v (n:ℝ) j z := by
    rcases le_total T (n:ℝ) with h|h
    · exact ((hv T hT).compatible (hv _ (by positivity)) h j).mono fun _ hz _ => hz
    have ha := ((hv _ (by positivity)).compatible (hv T hT) h j).symm
    rw [Filter.EventuallyEq,← subcylinder m h,
      ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)] at ha
    exact ha.mono fun _ hz ht => hz ⟨ht,mem_univ _⟩
  have ht : ∀ᵐ z ∂cylinder m T, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ae_all_iff.mpr he,ht] with z hz ht
  exact hz ⌈z.1⌉₊ ⟨ht.1,Nat.le_ceil _⟩

theorem lower_smul {I : Type*} {l : Filter I} {f : I → ℝ} {a : ℝ}
    (h : Lower l f a) (hτ : 0 ≤ τ) : Lower l (fun i => τ * f i) (τ * a) := by
  rcases hτ.eq_or_lt with he|he
  · subst τ
    simp only [zero_mul]
    exact Lower.of_tendsto tendsto_const_nhds
  intro b hb
  filter_upwards [h (b/τ) ((div_lt_iff₀ he).mpr (by linarith))] with i hi
  rw [mul_comm]
  exact (div_lt_iff₀ he).mp hi

theorem CurrentLimit.entropy (h : CurrentLimit R hp q τ w T)
    (s : SliceControl G R hp L T) (hl : LimitPath R hp q T)
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) :
    H m (q T) + τ * (∫ z, cost (Function.uncurry q) w z ∂cylinder m T) ≤ H m p := by
  have hs := (hl.lower s (right_mem_Icc.mpr hT)).2
  apply (hs.add (lower_smul h.lower hτ)).bound
  exact Eventually.of_forall fun n =>
    (R (mesh n)).prefix_entropy hp s.finite (mesh_pos n) hτ hT

end
end JabinWang.JFA.Split
