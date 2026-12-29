import JabinWang.JFA.WeightedAction
import JabinWang.JFA.CylinderLimit

/-!
# Finite reference measure on a time cylinder

The relative entropy integrated over the cylinder is bounded by the
slice bound times the length of the interval. There is no lower bound
on the density and no finite-volume assumption on the phase space.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open JabinWang.Existence
open scoped Topology ENNReal
variable {Y J : Type*} [MeasurableSpace Y] {m : Measure Y} {G : Weighting m}
    {p : Y → ℝ} {E L T : ℝ}

def Weighting.cyl (G : Weighting m) (T : ℝ) : Weighting (cylinder m T) where
  g w := G.g w.2
  measurable := G.measurable.comp measurable_snd
  positive _ := G.positive _

theorem Weighting.cyl_base (G : Weighting m) [SigmaFinite m] (T : ℝ) :
    (G.cyl T).base = cylinder G.base T := by
  have h := prod_withDensity (μ := volume.restrict (Icc 0 T)) (ν := m)
    (measurable_const (a := (1 : ℝ≥0∞))) G.measurable.ennreal_ofReal
  erw [withDensity_one] at h
  simp only [one_mul] at h
  exact h.symm

theorem Weighting.cyl_finite [SigmaFinite m] (hg : Density m G.g) (T : ℝ) :
    IsFiniteMeasure (G.cyl T).base := by
  haveI : IsProbabilityMeasure G.base := hg.probability
  rw [G.cyl_base,cylinder]
  infer_instance

theorem Slice.normalized_cost (s : Slice G p E L) (hg : Density m G.g) :
    Integrable (fun y => Existence.entropy (G.scale p y)) G.base ∧
      (∫ y, Existence.entropy (G.scale p y) ∂G.base) ≤ E + (1+L) := by
  haveI : IsProbabilityMeasure G.base := hg.probability
  have hd := G.scale_density s.toDensity
  have hi := s.relative.1
  have hsub : Integrable (fun y => boltz (G.scale p) y - G.scale p y) G.base := hi.sub hd.integrable
  refine ⟨hsub.add (integrable_const _),?_⟩
  change (∫ y, boltz (G.scale p) y - G.scale p y + 1 ∂G.base) ≤ _
  rw [integral_add hsub (integrable_const _),integral_sub hi hd.integrable,hd.mass]
  simpa [H,Measure.real] using s.relative_le

theorem integrate_slices [SigmaFinite m] {f : ℝ × Y → ℝ} (hf : Measurable f)
    (hn : ∀ w, 0 ≤ f w)
    (hi : ∀ t ∈ Icc 0 T, Integrable (fun y => f (t,y)) m ∧ (∫ y, f (t,y) ∂m) ≤ E) :
    Integrable f (cylinder m T) ∧
      (∫ w, f w ∂cylinder m T) ≤ ∫ _ : ℝ in Icc 0 T, E := by
  have hb : ∀ᵐ t ∂volume.restrict (Icc 0 T), (∫ y, f (t,y) ∂m) ≤ E :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hi t ht).2
  have h : Integrable f (cylinder m T) := by
    rw [cylinder,integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Icc).mono fun t ht => (hi t ht).1,?_⟩
    simp_rw [Real.norm_of_nonneg (hn _)]
    refine (integrable_const E).mono' hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    exact hb.mono fun t ht => (Real.norm_of_nonneg (integral_nonneg (fun y => hn (t,y)))).le.trans ht
  refine ⟨h,?_⟩
  rw [cylinder] at h ⊢
  rw [integral_prod _ h]
  exact integral_mono_ae h.integral_prod_left (integrable_const _) hb

variable [SigmaFinite m]

theorem cylinder_cost (hg : Density m G.g) (v : State (cylinder m T) J)
    (hs : ∀ t ∈ Icc 0 T, Slice G (fun y => v.p (t,y)) E L) :
    Integrable ((G.cyl T).scaleState v).H (G.cyl T).base ∧
      (∫ w, ((G.cyl T).scaleState v).H w ∂(G.cyl T).base) ≤
        ∫ _ : ℝ in Icc 0 T, E + (1+L) := by
  haveI : IsProbabilityMeasure G.base := hg.probability
  let u := (G.cyl T).scaleState v
  change Integrable u.H (G.cyl T).base ∧ (∫ w, u.H w ∂(G.cyl T).base) ≤ _
  have hh := integrate_slices (m := G.base) (T := T) (E := E + (1+L))
    u.H_measurable u.H_nonneg (fun t ht => (hs t ht).normalized_cost hg)
  rw [← G.cyl_base] at hh
  exact hh

end
end JabinWang.JFA.Split
