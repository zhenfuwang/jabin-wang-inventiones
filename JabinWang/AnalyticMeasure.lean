import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Measurability of analytic sets for the completion of any finite Borel measure
-/

namespace JabinWang

open MeasureTheory Filter Set Function
open scoped ENNReal Topology

namespace BorelRows

open PiNat

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A measurable superset also contains the measurable hull almost everywhere. -/
private theorem hull_subset {s t : Set X} (ht : MeasurableSet t) (h : s ⊆ t) :
    ∀ᵐ x ∂μ, x ∈ toMeasurable μ s → x ∈ t := by
  rw [← ae_restrict_iff' (measurableSet_toMeasurable μ s),
    Measure.restrict_toMeasurable (measure_ne_top μ s), ae_iff]
  change μ.restrict s tᶜ = 0
  rw [Measure.restrict_apply ht.compl, (disjoint_compl_left.mono_right h).inter_eq,
    measure_empty]

private abbrev Baire := ℕ → ℕ

private def level (n : ℕ) := range (fun p : Baire => cylinder p n)

private theorem countable_level (n : ℕ) : (level n).Countable := by
  refine (countable_range fun l : List ℕ => {p : Baire | res p n = l}).mono ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨res p n, (cylinder_eq_res p n).symm⟩

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- At a fixed level we can simultaneously enforce both the closure condition
and a choice of a child cylinder, outside a single null set. -/
private theorem descend (μ : Measure X) [IsFiniteMeasure μ] (f : Baire → X) (n : ℕ) :
    ∀ᵐ x ∂μ, ∀ U ∈ level n, x ∈ toMeasurable μ (f '' U) →
      x ∈ closure (f '' U) ∧
        ∃ q : Baire, q ∈ U ∧ x ∈ toMeasurable μ (f '' cylinder q (n + 1)) := by
  apply (ae_ball_iff (countable_level n)).mpr
  rintro _ ⟨p, rfl⟩
  let V := fun k => toMeasurable μ (f '' cylinder (update p n k) (n + 1))
  have h : f '' cylinder p n ⊆ ⋃ k, V k := by
    rw [← iUnion_cylinder_update p n, image_iUnion]
    exact iUnion_mono fun _ => subset_toMeasurable μ _
  filter_upwards [hull_subset (μ := μ) isClosed_closure.measurableSet
    (subset_closure (s := f '' cylinder p n)),
    hull_subset (μ := μ) (MeasurableSet.iUnion fun _ => measurableSet_toMeasurable μ _) h]
      with x hx hx' hmem
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hx' hmem)
  exact ⟨hx hmem, update p n k, update_mem_cylinder p n k, hk⟩

/-- Along a nested chain of cylinders the coordinates stabilize. -/
private theorem branch (p : ℕ → Baire) (hp : ∀ n, p (n + 1) ∈ cylinder (p n) n) :
    ∃ y : Baire, ∀ n, cylinder y n = cylinder (p n) n := by
  have h : ∀ m n, m + 1 ≤ n → p n m = p (m + 1) m := by
    intro m
    apply Nat.le_induction
    · rfl
    intro n hmn ih
    exact (mem_cylinder_iff.mp (hp n) m hmn).trans ih
  refine ⟨fun m => p (m + 1) m, fun n => mem_cylinder_iff_eq.mp ?_⟩
  exact mem_cylinder_iff.mpr fun m hm => (h m n hm).symm

variable [T2Space X]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- A point in all the closed cylinder images must be the value on the branch. -/
private theorem branch_value {f : Baire → X} (hf : Continuous f) {x : X} {y : Baire}
    (h : ∀ n, x ∈ closure (f '' cylinder y n)) : f y = x := by
  by_contra hne
  obtain ⟨u, v, hu, hv, hy, hx, huv⟩ := t2_separation hne
  obtain ⟨_, ⟨p, n, rfl⟩, hpy, hsub⟩ :=
    (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show y ∈ f ⁻¹' u from hy) (hu.preimage hf)
  rw [← mem_cylinder_iff_eq.mp hpy] at hsub
  obtain ⟨_, hz, z, hz', rfl⟩ := mem_closure_iff.mp (h n) v hv hx
  exact disjoint_left.mp huv (hsub hz') hz

/-- Universal measurability in the finite measure case. The argument only
requires a Hausdorff topology with measurable open sets on the target. -/
theorem analytic_nullMeasurableSet {s : Set X} (hs : AnalyticSet s) (μ : Measure X)
    [IsFiniteMeasure μ] : NullMeasurableSet s μ := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact nullMeasurableSet_empty
  refine ⟨toMeasurable μ (range f), measurableSet_toMeasurable _ _, ?_⟩
  filter_upwards [ae_all_iff.mpr (descend μ f)] with x hx
  apply propext
  refine ⟨fun h => subset_toMeasurable μ _ h, fun h => ?_⟩
  let A := fun n => {p : Baire // x ∈ toMeasurable μ (f '' cylinder p n)}
  have step : ∀ n, ∀ p : A n, ∃ q : A (n + 1), q.val ∈ cylinder p.val n := by
    intro n p
    obtain ⟨q, hq, hmem⟩ := (hx n _ ⟨p.val, rfl⟩ p.property).2
    exact ⟨⟨q, hmem⟩, hq⟩
  choose F hF using step
  let p₀ : A 0 := ⟨fun _ => 0, by simpa using h⟩
  let p : ∀ n, A n := Nat.rec (motive := A) p₀ F
  obtain ⟨y, hy⟩ := branch (fun n => (p n).val) (fun n => hF n (p n))
  refine ⟨y, branch_value hf fun n => ?_⟩
  rw [hy n]
  exact (hx n _ ⟨(p n).val, rfl⟩ (p n).property).1

end BorelRows

end JabinWang
