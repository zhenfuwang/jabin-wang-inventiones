import JabinWang.JFA.EdgeLimit

/-!
# Consistency of the limiting currents on nested time intervals
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal
variable {J Y : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Y]
    {m : Measure Y} [SigmaFinite m] {R : ℝ → Rule m J} {p : Y → ℝ}
    {hp : Density m p} {G : Weighting m} {L T t τ : ℝ} {q : ℝ → Y → ℝ}
    {w : J → ℝ × Y → ℝ}

structure CurrentLimit (R : ℝ → Rule m J) (hp : Density m p) (q : ℝ → Y → ℝ)
    (τ : ℝ) (w : J → ℝ × Y → ℝ) (T : ℝ) : Prop where
  measurable : ∀ j, Measurable (w j)
  finite : ∀ j, Integrable (w j) (cylinder m T)
  weak : ∀ j, Weak (cylinder m T) refinement (fun n => edge R hp τ n j) (w j)
  vacuum : ∀ j, ∀ᵐ z ∂cylinder m T, q z.1 z.2 = 0 → w j z = 0
  integrable : Integrable (cost (Function.uncurry q) w) (cylinder m T)
  lower : Lower refinement (fun n => ∫ z, edgeCost R hp τ n z ∂cylinder m T)
    (∫ z, cost (Function.uncurry q) w z ∂cylinder m T)

theorem current_limit (s : SliceControl G R hp L T) (hτ : 0 ≤ τ)
    (hT : 0 ≤ T) (hl : LimitPath R hp q T) :
    ∃ w, CurrentLimit R hp q τ w T := by
  obtain ⟨u,hu,he⟩ := after_limit s hτ hT hl
  have hcost : (fun z => ∑ j, u.I j z) =ᵐ[cylinder m T] cost (Function.uncurry q) u.w := by
    filter_upwards [he] with z hz
    simp only [cost,State.I,hz]
  have hi : Integrable (fun z => ∑ j, u.I j z) (cylinder m T) :=
    integrable_finset_sum _ fun j _ => hu.integrable j
  refine ⟨u.w,u.field,u.current,hu.weak.field,?_,hi.congr hcost,?_⟩
  · intro j
    filter_upwards [hu.vacuum j,he] with z hz he'
    exact fun h => hz (he'.trans h)
  · have hlo j := hu.lower j univ MeasurableSet.univ
    simp only [setIntegral_univ] at hlo
    have hsum := Lower.sum Finset.univ hlo
    rw [← integral_congr_ae hcost,integral_finset_sum _ (fun j _ => hu.integrable j)]
    have hadd (n) : (∫ z, edgeCost R hp τ n z ∂cylinder m T) =
        ∑ j, ∫ z, (afterState R hp τ T n).I j z ∂cylinder m T :=
      integral_finset_sum _ (fun j _ => (edge_bound R hp τ T n j).1)
    simp_rw [hadd]
    exact hsum

theorem subcylinder (m : Measure Y) [SigmaFinite m] (ht : t ≤ T) :
    (cylinder m T).restrict (Icc 0 t ×ˢ univ) = cylinder m t := by
  rw [cylinder_eq,cylinder_eq,Measure.restrict_restrict (measurableSet_Icc.prod MeasurableSet.univ),
    inter_eq_self_of_subset_left (prod_mono (Icc_subset_Icc_right ht) (Subset.refl _))]

theorem cylinder_le (m : Measure Y) [SigmaFinite m] (ht : t ≤ T) :
    cylinder m t ≤ cylinder m T := by
  rw [← subcylinder m ht]
  exact Measure.restrict_le_self

theorem CurrentLimit.compatible {v : J → ℝ × Y → ℝ}
    (a : CurrentLimit R hp q τ w t) (b : CurrentLimit R hp q τ v T)
    (ht : t ≤ T) (j : J) : w j =ᵐ[cylinder m t] v j := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (a.finite j)
    ((b.finite j).mono_measure (cylinder_le m ht))
  intro S hS _
  apply tendsto_nhds_unique ((a.weak j).on_set hS)
  rw [← subcylinder m ht]
  simp only [Measure.restrict_restrict hS]
  exact (b.weak j).on_set (hS.inter (measurableSet_Icc.prod MeasurableSet.univ))

omit [SigmaFinite m] in
theorem CurrentLimit.congr {v : J → ℝ × Y → ℝ}
    (a : CurrentLimit R hp q τ w T) (hm : ∀ j, Measurable (v j))
    (he : ∀ j, w j =ᵐ[cylinder m T] v j) : CurrentLimit R hp q τ v T := by
  have hc : cost (Function.uncurry q) w =ᵐ[cylinder m T] cost (Function.uncurry q) v := by
    filter_upwards [ae_all_iff.mpr he] with z hz
    simp only [cost,hz]
  refine ⟨hm,fun j => (a.finite j).congr (he j),?_,?_,a.integrable.congr hc,?_⟩
  · intro j f hf
    erw [← integral_congr_ae ((he j).mul (ae_eq_refl f))]
    exact a.weak j f hf
  · intro j
    filter_upwards [a.vacuum j,he j] with z hz hv
    exact fun h => hv.symm.trans (hz h)
  rw [← integral_congr_ae hc]
  exact a.lower

end
end JabinWang.JFA.Split
