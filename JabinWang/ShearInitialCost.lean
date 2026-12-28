import JabinWang.GreenSpeedPotential
import JabinWang.ShearTransportHeat

/-!
# A static integral criterion for the initial data
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

theorem site_absolute (i : Fin N) (p : State N m → ℝ) : site i p ≪ torusVolume m := by
  have h : lawOfDensity (base N m) p ≪ base N m := withDensity_absolutelyContinuous _ _
  exact (h.map (observe i).continuous.measurable).trans (by
    rw [(observe_preserving m i).map_eq])

theorem site_integrable_iff (hp : FiniteEntropyDensity (base N m) p)
    (i : Fin N) (hu : Measurable u) :
    Integrable u (site i p) ↔ Integrable (fun x => p x * u (observe i x)) (base N m) := by
  rw [site,integrable_map_measure hu.aestronglyMeasurable
    (observe i).continuous.measurable.aemeasurable,lawOfDensity,
    integrable_withDensity_iff_integrable_smul₀' hp.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integrable_congr (hp.nonneg.mono fun x hx => by
    simp only [Function.comp_apply,ENNReal.toReal_ofReal hx,smul_eq_mul])

/-- The same potential is tested against every label and every initial
law. This criterion contains no heat flow, diffusivity or time cutoff. -/
def FiniteCost (p : State N m → ℝ) (g : Cell m → ℝ) : Prop :=
  ∀ i : Fin N, Integrable (fun x => p x * cost g (observe i x)) (base N m)

theorem admissible_energy_iff (hm : 1 < m) (hp : FiniteEntropyDensity (base N m) p)
    (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    Admissible p g 1 1 ↔
      ∀ i, Green.energy (site i p) (lawOfDensity (torusVolume m) (fun y => ‖g y‖)) < ⊤ := by
  apply forall_congr'
  intro i
  haveI := site_probability hp.nonneg hp.mass i
  obtain ⟨hf,ha,ht⟩ := unit_transport hp i
  exact ht.energy_iff hm one_pos zero_le_one zero_le_one ha hg hi

theorem admissible_cost_iff (hm : 1 < m) (hp : FiniteEntropyDensity (base N m) p)
    (hg : Measurable g) (hi : Integrable g (torusVolume m)) :
    Admissible p g 1 1 ↔ FiniteCost p g := by
  apply forall_congr'
  intro i
  haveI := site_probability hp.nonneg hp.mass i
  obtain ⟨hf,ha,ht⟩ := unit_transport hp i
  exact (ht.cost_iff hm one_pos zero_le_one zero_le_one ha (site_absolute i p) hg hi).trans
    (site_integrable_iff hp i (cost_measurable hi))

end Shear

end

end JabinWang
