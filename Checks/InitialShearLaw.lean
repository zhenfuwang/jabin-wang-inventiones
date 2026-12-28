import Checks.InitialShearDensity
import JabinWang.RandomLabelMoment
import JabinWang.CoordinatePrimitive
import JabinWang.PeriodicCoordinateModel

/-!
# An exchangeable law with finite joint entropy and infinite shear moment
-/

namespace JabinWang
namespace Checks.InitialShear

open MeasureTheory Set Real PeriodicFlow
open scoped ENNReal Topology RealInnerProductSpace

variable {N k : ℕ} {T σ s : ℝ}
  {ρ : ℝ → (Fin N → Cell 2) → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell 2) → EuclideanSpace ℝ (Fin 2)}

open Existence

variable {d : ℕ}

theorem site (j : Fin d) :
    FiniteEntropyDensity (torusVolume d) (fun y => profile (y j)) ∧
    absoluteKL (torusVolume d) (fun y => profile (y j)) = ENNReal.ofReal (1 - log 2) := by
  have h := torus_projection j
  have hp := ae_of_all (torusVolume d) (fun y => profile_nonneg (y j))
  have hm := (integral_preserving h profile_measurable).trans profile_mass
  have hi := h.integrable_comp_of_integrable profile_entropy.1
  obtain ⟨ha,he⟩ := absoluteKL_formula hp hm
  refine ⟨⟨hp,hm,hi⟩,?_⟩
  rw [← profile_entropy.2,← integral_preserving h (profile_measurable.mul profile_measurable.log),
    ← he,ENNReal.ofReal_toReal (ha.mpr hi)]

noncomputable def initial (N : ℕ) (j : Fin d) : Config N d → ℝ :=
  randomLabel N (fun y => profile (y j))

theorem measurable (N : ℕ) (j : Fin d) : Measurable (initial N j) :=
  randomLabel_measurable N (profile_measurable.comp (measurable_pi_apply j))

theorem nonneg (j : Fin d) (x : Config N d) : 0 ≤ initial N j x :=
  randomLabel_nonneg (fun y : Cell d => profile_nonneg (y j)) x

theorem symmetric (N : ℕ) (j : Fin d) : ExchangeableDensity (torusVolume d) (initial N j) :=
  randomLabel_exchangeable _ _ _

theorem finite (hN : 0 < N) (j : Fin d) :
    FiniteEntropyDensity (base N d) (initial N j) ∧
    absoluteKL (base N d) (initial N j) ≤ ENNReal.ofReal (1 - log 2) := by
  rw [← (site j).2]
  exact randomLabel_entropy hN (profile_measurable.comp (measurable_pi_apply j))
    (fun y => profile_nonneg (y j)) (site j).1

theorem kl (hN : 0 < N) (j : Fin d) :
    particleKL (torusVolume d) (initial N j) (fun _ => 1) ≤ ENNReal.ofReal (1 - log 2) / N := by
  rw [← (site j).2]
  exact randomLabel_particleKL hN (profile_measurable.comp (measurable_pi_apply j))
    (fun y => profile_nonneg (y j)) (site j).1

theorem lift (N : ℕ) (j : Fin d) :
    initial N j = fun x => initial N (0 : Fin 1) (project (singleAxis j) x) := rfl

theorem not_square (hN : 0 < N) :
    ¬ MemLp (initial N (1 : Fin 2)) 2 (base N 2) := by
  intro hi
  have hv := randomLabel_square (profile_measurable.comp (measurable_pi_apply (1 : Fin 2)))
    (fun y : Cell 2 => profile_nonneg (y 1)) ⟨0,hN⟩ hi
  apply singularProfile_cell_not_memLp
  simpa [Function.comp_def,profile] using hv.mul_const (2 : ℝ)

/-- The external field is integrable in space. Even its first moment
under the initial law diverges at every label. -/
theorem no_moment (i : Fin N) :
    ¬ Integrable (fun x => shearField singularProfile (x i))
      (lawOfDensity (base N 2) (initial N 1)) := by
  intro hi
  have hu : Measurable (fun y : Cell 2 => singularProfile (y 1)) :=
    singularProfile_measurable.comp (measurable_pi_apply _)
  have hv := randomLabel_moment (profile_measurable.comp (measurable_pi_apply (1 : Fin 2)))
    (fun y : Cell 2 => profile_nonneg (y 1)) hu.norm i
    (by simpa only [shearField_norm] using hi.norm)
  apply singularProfile_cell_not_memLp
  apply (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
  refine (hv.mul_const (2 : ℝ)).congr (ae_of_all _ fun y => ?_)
  change profile (y 1) * ‖singularProfile (y 1)‖ * 2 = singularProfile (y 1) ^ 2
  have hx : 0 ≤ singularProfile (y 1) := Real.rpow_nonneg (Int.fract_nonneg _) _
  rw [norm_of_nonneg hx,profile]
  ring

end Checks.InitialShear

end JabinWang
