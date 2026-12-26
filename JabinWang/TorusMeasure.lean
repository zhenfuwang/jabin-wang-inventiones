import JabinWang.LiftLogTests
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Reference measures for periodic tests

The half-open unit cell represents each point of the flat torus once.
Time-position marginals of the particle law are absolutely continuous
with respect to the ambient space-time Haar measure used for convolution.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ENNReal

/-- Ambient coordinates for the unit cell. -/
abbrev Cell (d : ℕ) := Fin d → ℝ

/-- Lebesgue measure restricted to the half-open unit cell. -/
noncomputable def torusVolume (d : ℕ) : Measure (Cell d) :=
  volume.restrict (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1)

instance (d : ℕ) : IsProbabilityMeasure (torusVolume d) := by
  constructor
  rw [torusVolume, Measure.restrict_apply_univ,
    Real.volume_pi_Ico (a := fun _ : Fin d => 0) (b := fun _ => 1)]
  simp

/-- The ambient product measure for space-time mollification. -/
noncomputable abbrev cellTimeVolume (d : ℕ) : Measure (ℝ × Cell d) :=
  (volume : Measure ℝ).prod volume

variable {X : Type*} [MeasurableSpace X] {N d : ℕ}

/-- The mass of the space-time particle law equals the length of the time
interval whenever the particle density has mass one at each time. -/
theorem particleLaw_mass {ρ : ℝ → (Fin N → X) → ℝ} {ν : Measure X} [IsProbabilityMeasure ν]
    {s : ℝ} (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 s, (∫ x, ρ q x ∂(Measure.pi fun _ => ν)) = 1) :
    particleLaw (Measure.pi fun _ => ν) ρ s univ = ENNReal.ofReal s := by
  let m := Measure.pi (fun _ : Fin N => ν)
  have h : ∀ᵐ q ∂volume.restrict (Ioc 0 s), (∫⁻ x, ENNReal.ofReal (ρ q x) ∂m) = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    have hq1 : ∫ x, ρ q x ∂m = 1 := hmass q (Ioc_subset_Icc_self hq)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hq1)
      (ae_of_all _ (hp q)), hq1, ENNReal.ofReal_one]
  have hρ : Measurable (fun z : ℝ × (Fin N → X) => ENNReal.ofReal (ρ z.1 z.2)) :=
    hm.ennreal_ofReal
  rw [particleLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_prod _ hρ.aemeasurable]
  change (∫⁻ q, ∫⁻ x, ENNReal.ofReal (ρ q x) ∂m ∂volume.restrict (Ioc 0 s)) = _
  rw [lintegral_congr_ae h, lintegral_const, one_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero]

theorem particleLaw_finite {ρ : ℝ → (Fin N → X) → ℝ} {ν : Measure X} [IsProbabilityMeasure ν]
    {s : ℝ} (hm : Measurable (Function.uncurry ρ)) (hp : ∀ q x, 0 ≤ ρ q x)
    (hmass : ∀ q ∈ Icc 0 s, (∫ x, ρ q x ∂(Measure.pi fun _ => ν)) = 1) :
    IsFiniteMeasure (particleLaw (Measure.pi fun _ => ν) ρ s) :=
  ⟨by rw [particleLaw_mass hm hp hmass]; exact ENNReal.ofReal_lt_top⟩

/-- Null sets for the ambient Haar measure are null for the law of each
particle with time, independently of any symmetry of the joint density. -/
theorem timePosition_ac (ρ : ℝ → (Fin N → Cell d) → ℝ) (s : ℝ) (i : Fin N) :
    (particleLaw (Measure.pi fun _ => torusVolume d) ρ s).map (timePosition i) ≪
      cellTimeVolume d := by
  let m := (volume : Measure ℝ).restrict (Ioc 0 s)
  let μ := Measure.pi (fun _ : Fin N => torusVolume d)
  have hmap : MeasurePreserving (timePosition i) (m.prod μ) (m.prod (torusVolume d)) :=
    (MeasurePreserving.id m).prod (measurePreserving_eval (fun _ : Fin N => torusVolume d) i)
  have h : particleLaw μ ρ s ≪ m.prod μ := withDensity_absolutelyContinuous _ _
  have h' := h.map hmap.measurable
  rw [hmap.map_eq] at h'
  have ht : m ≪ volume := Measure.absolutelyContinuous_restrict
  have hx : torusVolume d ≪ volume := Measure.absolutelyContinuous_restrict
  exact h'.trans (ht.prod hx)

end JabinWang
