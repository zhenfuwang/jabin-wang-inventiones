import JabinWang.JFA.CylinderWeight

/-!
# Space-time compactness from entropy bounds on slices

A moment-weighted entropy estimate is used only to obtain compactness.
The conclusion is weak L¹ convergence and local lower semicontinuity
in the original phase volume.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal

variable {Y J : Type*} [MeasurableSpace Y] {m : Measure Y} [SigmaFinite m]
    {G : Weighting m} {T E L A : ℝ}
    {v : ℕ → State (cylinder m T) J}

theorem cylinder_compact (hg : Density m G.g)
    (hs : ∀ n t, t ∈ Icc 0 T → Slice G (fun y => (v n).p (t,y)) E L)
    (hi : ∀ n j, Integrable ((v n).I j) (cylinder m T))
    (hz : ∀ n j, ∀ᵐ w ∂cylinder m T, (v n).p w = 0 → (v n).w j w = 0)
    (hb : ∀ n j, (∫ w, (v n).I j w ∂cylinder m T) ≤ A) :
    ∃ q, ActionLimit v q := by
  let Gt := G.cyl T
  letI : IsFiniteMeasure Gt.base := Weighting.cyl_finite hg T
  have hu : UniformCost (fun n => Gt.scaleState (v n)) := by
    refine ⟨fun n => ⟨(cylinder_cost hg (v n) (hs n)).1,
      fun j => (Gt.state_action (v n) j).mpr (hi n j),
      fun j => (Gt.state_vacuum (v n) j).mpr (hz n j)⟩,?_,
      ⟨∫ _ : ℝ in Icc 0 T, E + (1+L),fun n => (cylinder_cost hg (v n) (hs n)).2⟩,
      ⟨A,fun n j => (Gt.integral_cost (v n) j).le.trans (hb n j)⟩⟩
    refine ⟨∫ _ : ℝ in Icc 0 T, (1:ℝ),fun n => ?_⟩
    have h := integrate_slices (T := T) (m := m) (E := 1)
      (v n).measurable (v n).nonneg (fun t ht =>
        ⟨(hs n t ht).integrable,(hs n t ht).mass.le⟩)
    exact (Gt.integral_scale _).le.trans h.2
  obtain ⟨q,hq⟩ := uniform_cost_compact hu
  exact ⟨Gt.restoreState q,Gt.restore_limit hq⟩

variable [Fintype J] [DecidableEq J] {R : ℝ → Rule m J} {p : Y → ℝ} {hp : Density m p}
    {τ : ℝ} {q : ℝ → Y → ℝ}

def beforeState (R : ℝ → Rule m J) (hp : Density m p) (T : ℝ) (n : ℕ) :
    State (cylinder m T) J where
  p := Function.uncurry (incoming R hp n)
  w _ _ := 0
  nonneg _ := ((R (mesh n)).before_density hp _ _).nonneg _
  measurable := ((R (mesh n)).before_path hp _ T).measurable
  field _ := measurable_const
  mass := ((R (mesh n)).before_path hp _ T).integrable
  current _ := integrable_zero _ _ _

def afterState (R : ℝ → Rule m J) (hp : Density m p) (τ T : ℝ) (n : ℕ) :
    State (cylinder m T) J where
  p := Function.uncurry (outgoing R hp n)
  w := edge R hp τ n
  nonneg _ := ((R (mesh n)).after_density hp _ _).nonneg _
  measurable := ((R (mesh n)).after_path hp _ T).measurable
  field := (R (mesh n)).measurable_currents hp _ _
  mass := ((R (mesh n)).after_path hp _ T).integrable
  current := (R (mesh n)).integrable_currents hp (mesh_pos n) τ T

omit [SigmaFinite m] in
theorem before_path (R : ℝ → Rule m J) (hp : Density m p) (T : ℝ) (n : ℕ) :
    DensityPath m (incoming R hp n) T := (R (mesh n)).before_path hp (mesh n) T

omit [SigmaFinite m] in
theorem after_path (R : ℝ → Rule m J) (hp : Density m p) (T : ℝ) (n : ℕ) :
    DensityPath m (outgoing R hp n) T := (R (mesh n)).after_path hp (mesh n) T

theorem LimitPath.cylinder_left (h : LimitPath R hp q T) (s : SliceControl G R hp L T) :
    Weak (cylinder m T) refinement (fun n => Function.uncurry (incoming R hp n))
      (Function.uncurry q) := by
  have hz (n j w) : (beforeState R hp T n).I j w = 0 := by simp [State.I,action,beforeState]
  obtain ⟨u,hu⟩ := cylinder_compact (v := beforeState R hp T) s.normalized s.left
    (fun n j => by simp only [show (beforeState R hp T n).I j = 0 from funext (hz n j)]
                   exact integrable_zero _ _ _)
    (fun _ _ => ae_of_all _ fun _ _ => rfl)
    (A := 0) (fun n j => by simp [hz])
  have he := h.left.identify (before_path R hp T) h.path u.mass hu.weak.density
  intro f hf
  erw [← integral_congr_ae (he.mul (ae_eq_refl f))]
  exact hu.weak.density f hf

end
end JabinWang.JFA.Split
