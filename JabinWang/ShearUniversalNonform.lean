import JabinWang.ShearCoordinateForm
import JabinWang.ShearCoordinateCost
import JabinWang.ShearPlanarNonform

/-!
# Universal speeds beyond form bounds in every transverse dimension at least two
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


variable {a b δ r L : ℝ}

variable {d : ℕ} {ι : Fin m ↪ Fin d} {ν ξ : Measure (Cell d)}

theorem exponential_coordinates_all (ι : Fin m ↪ Fin d) (hg : Speed g) :
    ExponentialCost (g ∘ coordinates ι) ↔ ExponentialCost g := by
  rcases le_or_gt m 1 with hm|hm
  · exact iff_of_true (exponential_form (hg.coordinates ι)
      (coordinates_multiplier_low hm ι hg.measurable hg.integrable).formMultiplier)
      (exponential_low (by omega) hg.measurable hg.integrable)
  exact exponential_coordinates hm ι hg

theorem speed_form_low (hm : m ≤ 1) (hg : Speed g) : FormMultiplier g :=
  (coordinates_multiplier_low hm (Function.Embedding.refl _) hg.measurable
    hg.integrable).formMultiplier

/-- The same planar profile works for all choices of two distinct
transverse coordinates in all higher dimensions. -/
theorem planar_universal (ha : 0 < a) :
    ∃ g : Cell 2 → ℝ, Speed g ∧ (∀ x, 0 ≤ g x) ∧
      ∀ (d : ℕ) (ι : Fin 2 ↪ Fin d), (∫ x, g (coordinates ι x) ∂torusVolume d) ≤ a ∧
        ¬ FormMultiplier (g ∘ coordinates ι) ∧ ExponentialCost (g ∘ coordinates ι) := by
  obtain ⟨g,hg,hn,hi,hf⟩ := planar_nonform ha
  refine ⟨g,hg,hn,fun d ι => ⟨?_,fun h => hf (form_restrict ι hg.measurable h),
    (exponential_coordinates_all ι hg).mpr
      (exponential_low le_rfl hg.measurable hg.integrable)⟩⟩
  exact (integral_preserving (coordinates_preserving ι) hg.measurable).trans_le hi

theorem nonform_speed_iff (ha : 0 < a) :
    (∃ g : Cell m → ℝ, Speed g ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, g x ∂torusVolume m) ≤ a ∧ ¬ FormMultiplier g ∧ ExponentialCost g) ↔ 2 ≤ m := by
  constructor
  · rintro ⟨_,hg,_,_,hf,_⟩
    by_contra! h
    exact hf (speed_form_low (by omega) hg)
  intro hm
  obtain ⟨g,hg,hn,h⟩ := planar_universal ha
  let ι := Fin.castLEEmb hm
  exact ⟨g ∘ coordinates ι,hg.coordinates ι,fun _ => hn _,h m ι⟩

end Shear

end

end JabinWang
