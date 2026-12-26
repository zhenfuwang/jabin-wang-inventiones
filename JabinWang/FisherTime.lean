import JabinWang.EntropyStep
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time integration of Fisher information

The space-time particle law weights each score by the particle density.
Removing this weight from the measure and applying Fubini identifies the
energy in Lemma 2 with the integral of the spatial Fisher information.
-/

namespace JabinWang

open Finset MeasureTheory Set
open scoped ENNReal

variable {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] {N : ℕ}

/-- Fisher information per particle at time `s`. For relative Fisher information,
use the difference of particle and reference scores as the field `u`. -/
noncomputable def spatialFisher (ν : Measure Y) (ρ : ℝ → Y → ℝ)
    (u : Fin N → ℝ × Y → E) (s : ℝ) : ℝ :=
  (∑ i, ∫ x, ρ s x * ‖u i (s, x)‖ ^ 2 ∂ν) / N

variable {ν : Measure Y} {ρ : ℝ → Y → ℝ} {u v : Fin N → ℝ × Y → E} {t : ℝ}

theorem spatialFisher_nonneg (hρ : ∀ s x, 0 ≤ ρ s x) (s : ℝ) :
    0 ≤ spatialFisher ν ρ u s :=
  div_nonneg (sum_nonneg fun _ _ => integral_nonneg fun _ =>
    mul_nonneg (hρ _ _) (sq_nonneg _)) (Nat.cast_nonneg _)

variable [SigmaFinite ν]

omit [SigmaFinite ν] in
/-- Undo the space-time density in a squared score integral. -/
theorem integrable_weighted_score (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    {w : ℝ × Y → E} (hw2 : MemLp w 2 (particleLaw ν ρ t)) :
    Integrable (fun z : ℝ × Y => ρ z.1 z.2 * ‖w z‖ ^ 2)
      ((volume.restrict (Ioc 0 t)).prod ν) := by
  let m : Measure ℝ := volume.restrict (Ioc 0 t)
  have hw : Measurable (fun z : ℝ × Y => ENNReal.ofReal (ρ z.1 z.2)) := hm.ennreal_ofReal
  have hfin : ∀ᵐ z ∂m.prod ν, ENNReal.ofReal (ρ z.1 z.2) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hi := hw2.integrable_norm_pow (p := 2) (by decide)
  have h := (integrable_withDensity_iff_integrable_smul' hw hfin).mp hi
  simpa only [ENNReal.toReal_ofReal (hρ _ _), smul_eq_mul] using h

/-- Spatial integrability of all score components at almost every time. -/
theorem ae_integrable_spatial_score (hm : Measurable (Function.uncurry ρ))
    (hρ : ∀ s x, 0 ≤ ρ s x) (hu : ∀ i, MemLp (u i) 2 (particleLaw ν ρ t)) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i,
      Integrable (fun x => ρ s x * ‖u i (s, x)‖ ^ 2) ν := by
  rw [← restrict_Ioc_eq_restrict_Icc, ae_all_iff]
  exact fun i => (integrable_weighted_score hm hρ (hu i)).prod_right_ae

/-- The space-time energy equals the time integral of the spatial energy.
Square integrability under the weighted law suffices for both conclusions. -/
theorem scoreEnergy_eq_integral_spatialFisher (ht : 0 ≤ t)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw ν ρ t)) :
    scoreEnergy (particleLaw ν ρ t) u / N = ∫ s in (0 : ℝ)..t, spatialFisher ν ρ u s ∧
      IntervalIntegrable (spatialFisher ν ρ u) volume 0 t := by
  let m : Measure ℝ := volume.restrict (Ioc 0 t)
  let K (i : Fin N) (z : ℝ × Y) := ρ z.1 z.2 * ‖u i z‖ ^ 2
  let F (i : Fin N) (s : ℝ) := ∫ x, K i (s, x) ∂ν
  have hw : Measurable (fun z : ℝ × Y => ENNReal.ofReal (ρ z.1 z.2)) := hm.ennreal_ofReal
  have hfin : ∀ᵐ z ∂m.prod ν, ENNReal.ofReal (ρ z.1 z.2) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hK (i : Fin N) : Integrable (K i) (m.prod ν) := by
    exact integrable_weighted_score hm hρ (hu i)
  have hF (i : Fin N) : Integrable (F i) m := (hK i).integral_prod_left
  constructor
  · rw [intervalIntegral.integral_of_le ht]
    change (∑ i, ∫ z, ‖u i z‖ ^ 2 ∂particleLaw ν ρ t) / (N : ℝ) =
      ∫ s, (∑ i, F i s) / (N : ℝ) ∂m
    rw [integral_div, integral_finset_sum univ (fun i _ => hF i)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [particleLaw, integral_withDensity_eq_integral_toReal_smul hw hfin]
    simp only [ENNReal.toReal_ofReal (hρ _ _), smul_eq_mul]
    exact integral_prod _ (hK i)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (integrable_finset_sum univ (fun i _ => hF i)).div_const (N : ℝ)

/-- The Fisher identity in `EntropyStep` follows for the difference of the two scores. -/
theorem scoreEnergy_sub_eq_integral_spatialFisher (ht : 0 ≤ t)
    (hm : Measurable (Function.uncurry ρ)) (hρ : ∀ s x, 0 ≤ ρ s x)
    (hu : ∀ i, MemLp (u i) 2 (particleLaw ν ρ t))
    (hv : ∀ i, MemLp (v i) 2 (particleLaw ν ρ t)) :
    scoreEnergy (particleLaw ν ρ t) (u - v) / N =
        (∫ s in (0 : ℝ)..t, spatialFisher ν ρ (u - v) s) ∧
      IntervalIntegrable (spatialFisher ν ρ (u - v)) volume 0 t :=
  scoreEnergy_eq_integral_spatialFisher ht hm hρ fun i => (hu i).sub (hv i)

end JabinWang
