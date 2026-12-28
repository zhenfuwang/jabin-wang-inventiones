import JabinWang.DensityImage
import JabinWang.ParticlePinsker
import JabinWang.DensityKL

/-!
# Entropy identities and Pinsker's inequality for densities with vacuum
-/

namespace JabinWang

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p q : X → ℝ} {u v : Y → ℝ} {P : X → Y}

/-- Both densities may vanish. The support condition is one-sided,
as required by the order of the relative entropy. -/
structure DominatedDensities (μ : Measure X) (p q : X → ℝ) : Prop where
  left : Measurable p
  right : Measurable q
  nonneg : ∀ᵐ x ∂μ, 0 ≤ p x
  nonneg' : ∀ᵐ x ∂μ, 0 ≤ q x
  mass : (∫ x, p x ∂μ) = 1
  mass' : (∫ x, q x ∂μ) = 1
  support : ∀ᵐ x ∂μ, q x = 0 → p x = 0

namespace DominatedDensities

variable (h : DominatedDensities μ p q)
include h

theorem cancel : ∀ᵐ x ∂μ, q x * (p x / q x) = p x := by
  filter_upwards [h.support] with x hx
  by_cases hz : q x = 0
  · simp [hz,hx hz]
  exact mul_div_cancel₀ _ hz

theorem ratio_nonneg : ∀ᵐ x ∂lawOfDensity μ q, 0 ≤ p x / q x :=
  (ae_withDensity_iff h.right.ennreal_ofReal).mpr
    ((h.nonneg.and h.nonneg').mono fun _ hx _ => div_nonneg hx.1 hx.2)

theorem ratio_mass : (∫ x, p x / q x ∂lawOfDensity μ q) = 1 := by
  rw [density_integral h.right h.nonneg',integral_congr_ae h.cancel,h.mass]

theorem ratio_pair (f : X → ℝ) :
    (∫ x, (p x / q x) * f x ∂lawOfDensity μ q) = ∫ x, p x * f x ∂μ := by
  rw [density_integral h.right h.nonneg']
  refine integral_congr_ae (h.cancel.mono fun x hx => ?_)
  simp only [← mul_assoc,hx]

theorem ratio_integrable (f : X → ℝ) :
    Integrable (fun x => (p x / q x) * f x) (lawOfDensity μ q) ↔
      Integrable (fun x => p x * f x) μ := by
  rw [density_integrable h.right h.nonneg']
  refine integrable_congr (h.cancel.mono fun x hx => ?_)
  simp only [← mul_assoc,hx]

theorem relative : densityKL μ p q = absoluteKL (lawOfDensity μ q) (fun x => p x / q x) := by
  have he : (lawOfDensity μ q).withDensity (fun x => ENNReal.ofReal (p x / q x)) =
      lawOfDensity μ p := by
    rw [lawOfDensity,← withDensity_mul μ h.right.ennreal_ofReal
      (h.left.div h.right).ennreal_ofReal]
    refine withDensity_congr_ae ((h.cancel.and h.nonneg').mono fun x hx => ?_)
    simp only [Pi.mul_apply,← ENNReal.ofReal_mul hx.2,hx.1]
  unfold absoluteKL densityKL
  rw [he]
  simp [lawOfDensity]

theorem formula :
    (densityKL μ p q ≠ ∞ ↔ Integrable (fun x => p x * Real.log (p x / q x)) μ) ∧
      (densityKL μ p q).toReal = ∫ x, p x * Real.log (p x / q x) ∂μ := by
  haveI := lawOfDensity_probability h.nonneg' h.mass'
  rw [h.relative,← h.ratio_integrable (fun x => Real.log (p x / q x)),
    ← h.ratio_pair (fun x => Real.log (p x / q x))]
  exact absoluteKL_formula h.ratio_nonneg h.ratio_mass

theorem pinsker (hi : Integrable (fun x => p x * Real.log (p x / q x)) μ) :
    (∫ x, ‖(p - q) x‖ ∂μ)^2 ≤ 2 * (∫ x, p x * Real.log (p x / q x) ∂μ) := by
  haveI := lawOfDensity_probability h.nonneg' h.mass'
  have hp := integrable_of_integral_eq_one h.mass
  have hq := integrable_of_integral_eq_one h.mass'
  obtain ⟨φ,hf,hb,he⟩ := l1_sign_test h.left h.right hp hq
  rw [he,← density_integral h.right h.nonneg' φ]
  apply test_gap_sq_le h.mass hf hb
  intro ψ hψ
  rw [← h.ratio_pair ψ,← h.ratio_pair (fun x => Real.log (p x / q x))]
  exact entropy_variational h.ratio_nonneg h.ratio_mass
    ((h.ratio_integrable _).mpr hi) ((h.ratio_integrable _).mpr (hψ.weighted hp))
    (hψ.exponential.integrable _)

end DominatedDensities

end JabinWang
