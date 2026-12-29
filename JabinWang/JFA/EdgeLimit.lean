import JabinWang.JFA.CylinderCompact

/-!
# Extracting the scalar velocity currents on a bounded interval
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped ENNReal Topology
variable {J Y : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Y]
    {m : Measure Y} [SigmaFinite m] {R : ℝ → Rule m J} {p : Y → ℝ}
    {hp : Density m p} {G : Weighting m} {L T τ : ℝ} {q : ℝ → Y → ℝ}

omit [SigmaFinite m] in
theorem edge_measurable (R : ℝ → Rule m J) (hp : Density m p) (τ : ℝ) (n : ℕ) (j : J) :
    Measurable (edge R hp τ n j) :=
  (R (mesh n)).measurable_currents hp _ _ _

theorem edge_integrable (R : ℝ → Rule m J) (hp : Density m p) (τ T : ℝ) (n : ℕ) (j : J) :
    Integrable (edge R hp τ n j) (cylinder m T) :=
  (R (mesh n)).integrable_currents hp (mesh_pos n) τ T j

theorem edgeCost_integrable (R : ℝ → Rule m J) (hp : Density m p) (τ T : ℝ) (n : ℕ) :
    Integrable (edgeCost R hp τ n) (cylinder m T) :=
  (R (mesh n)).integrable_production hp (mesh_pos n) τ T

theorem edge_bound (R : ℝ → Rule m J) (hp : Density m p) (τ T : ℝ) (n : ℕ) (j : J) :
    Integrable ((afterState R hp τ T n).I j) (cylinder m T) ∧
    (∫ w, (afterState R hp τ T n).I j w ∂cylinder m T) ≤
      ∫ w, edgeCost R hp τ n w ∂cylinder m T := by
  let v := afterState R hp τ T n
  have hf (w) : v.I j w ≤ edgeCost R hp τ n w := Finset.single_le_sum
    (f := fun a => v.I a w) (fun a _ => v.I_nonneg a w) (Finset.mem_univ j)
  have hc := edgeCost_integrable R hp τ T n
  have hi := hc.mono' (v.I_measurable j).aestronglyMeasurable
    (ae_of_all _ fun w => (Real.norm_of_nonneg (v.I_nonneg j w)).le.trans (hf w))
  exact ⟨hi,integral_mono hi hc hf⟩

theorem edge_uniform (s : SliceControl G R hp L T) (hτ : 0 ≤ τ) (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ n j, (∫ w, (afterState R hp τ T n).I j w ∂cylinder m T) ≤ C := by
  rcases hτ.eq_or_lt with he|he
  · subst τ
    refine ⟨0,fun n j => ?_⟩
    have hz (w) : (afterState R hp 0 T n).I j w = 0 := by
      simp [State.I,action,afterState,edge,Rule.currents,Rule.flux,current,amplitude]
    simp [hz]
  refine ⟨(H m p + (1+L))/τ,fun n j => (edge_bound R hp τ T n j).2.trans ?_⟩
  rw [le_div_iff₀ he,mul_comm]
  exact s.production_bound hτ hT n

theorem after_limit (s : SliceControl G R hp L T) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hl : LimitPath R hp q T) :
    ∃ u, ActionLimit (afterState R hp τ T) u ∧
      u.p =ᵐ[cylinder m T] Function.uncurry q := by
  obtain ⟨C,hC⟩ := edge_uniform s hτ hT
  obtain ⟨u,hu⟩ := cylinder_compact (v := afterState R hp τ T) s.normalized s.right
    (fun n j => (edge_bound R hp τ T n j).1)
    (fun n j => ae_of_all _ fun w => (R (mesh n)).vacuum hp τ (mesh n) j w) hC
  exact ⟨u,hu,hl.right.identify (after_path R hp T) hl.path u.mass hu.weak.density⟩

theorem LimitPath.cylinder_right (h : LimitPath R hp q T) (s : SliceControl G R hp L T)
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) :
    Weak (cylinder m T) refinement (fun n => Function.uncurry (outgoing R hp n))
      (Function.uncurry q) := by
  obtain ⟨u,hu,he⟩ := after_limit s hτ hT h
  intro f hf
  erw [← integral_congr_ae (he.mul (ae_eq_refl f))]
  exact hu.weak.density f hf

end
end JabinWang.JFA.Split
