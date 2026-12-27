import JabinWang.EntropyTilt
import JabinWang.ParticlePinsker

/-!
# A symmetric sign and a rank-one interaction
-/

namespace JabinWang
open MeasureTheory InformationTheory Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {φ : X → ℝ} {a b : ℝ} {N : ℕ}

/-- A measurable symmetric sign under the sampling law. -/
structure FairSign (μ : Measure X) (φ : X → ℝ) : Prop where
  measurable : Measurable φ
  sq : ∀ x, φ x ^ 2 = 1
  mean : ∫ x, φ x ∂μ = 0

noncomputable def rankInteraction (b : ℝ) (φ : X → ℝ) (x y : X) : ℝ := b * φ x * φ y

namespace FairSign

omit [IsProbabilityMeasure μ] in
theorem cases (h : FairSign μ φ) (x : X) : φ x = 1 ∨ φ x = -1 := by
  have he : (φ x - 1) * (φ x + 1) = 0 := by nlinarith [h.sq x]
  exact (mul_eq_zero.mp he).imp (fun h => by linarith) (fun h => by linarith)

omit [IsProbabilityMeasure μ] in
theorem abs_eq (h : FairSign μ φ) (x : X) : |φ x| = 1 := by
  rcases h.cases x with he|he <;> simp [he]

omit [IsProbabilityMeasure μ] in
theorem observable (h : FairSign μ φ) : BoundedObservable φ :=
  ⟨h.measurable,1,fun x => (h.abs_eq x).le⟩

theorem average (h : FairSign μ φ) (F : ℝ → ℝ) :
    (∫ x, F (φ x) ∂μ) = (F 1 + F (-1)) / 2 := by
  let c := (F 1 + F (-1)) / 2
  let d := (F 1 - F (-1)) / 2
  have he (x : X) : F (φ x) = c + d * φ x := by
    rcases h.cases x with hx|hx <;> rw [hx] <;> unfold c d <;> ring
  simp_rw [he]
  rw [integral_add (integrable_const _) ((h.observable.integrable μ).const_mul d),
    integral_const_mul,h.mean]
  simp [c]

omit [IsProbabilityMeasure μ] in
theorem rank_measurable (h : FairSign μ φ) (b : ℝ) :
    Measurable (Function.uncurry (rankInteraction b φ)) :=
  (measurable_const.mul (h.measurable.comp measurable_fst)).mul (h.measurable.comp measurable_snd)

omit [IsProbabilityMeasure μ] in
theorem rank_centered (h : FairSign μ φ) (b : ℝ) :
    DoubleCentered μ (rankInteraction b φ) := by
  constructor
  · intro y
    unfold rankInteraction
    rw [integral_mul_const,integral_const_mul,h.mean,mul_zero,zero_mul]
  · intro x
    unfold rankInteraction
    rw [integral_const_mul,h.mean,mul_zero]

omit [IsProbabilityMeasure μ] in
theorem rank_abs (h : FairSign μ φ) (b : ℝ) (x y : X) : |rankInteraction b φ x y| = |b| := by
  simp [rankInteraction,abs_mul,h.abs_eq]

end FairSign

end JabinWang
