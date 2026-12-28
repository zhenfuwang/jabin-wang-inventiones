import JabinWang.TorusWeightScore
import JabinWang.FormDensity

/-!
# Form bounds for the regularized image of a law with finite score
-/

namespace JabinWang

open MeasureTheory Real Filter Set Finset
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Cell d} {b : Ω → ℝ} {H : Fin d → Ω → ℝ} {p g f k : Cell d → ℝ} {C : ℝ}

/-- A score on the original space representing the coordinate derivatives
of the law of X on the torus. Only its second moments are used. -/
structure TorusScore (μ : Measure Ω) (X : Ω → Cell d) (H : Fin d → Ω → ℝ) : Prop where
  measurable : Measurable X
  ac : ∀ {P : Cell d → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ z ∂μ, P (X z)
  integrable : ∀ j, Integrable (H j) μ
  square : ∀ j, Integrable (fun z => H j z ^ 2) μ
  parts : ∀ j ψ, PeriodicTest ψ →
    (∫ z, cellPartial j ψ (X z) ∂μ) = -(∫ z, H j z * ψ (X z) ∂μ)

noncomputable def scoreCost (μ : Measure Ω) (H : Fin d → Ω → ℝ) :=
  μ.real univ + ∑ j, (∫ z, H j z ^ 2 ∂μ) / 4

theorem scoreCost_nonneg (μ : Measure Ω) (H : Fin d → Ω → ℝ) :
    0 ≤ scoreCost μ H :=
  add_nonneg measureReal_nonneg (sum_nonneg fun _ _ =>
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num))

variable [IsFiniteMeasure μ]

theorem TorusScore.smooth (h : TorusScore μ X H) (hk : FormBound k C)
    (hp : TorusWeight μ X (fun _ => 1) p) (n : ℕ) :
    (∫ x, |k x| * smoothSeq volume p n x ∂torusVolume d) ≤ C * scoreCost μ H := by
  have hi : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  choose G hG using fun j => exists_torusWeight h.measurable h.ac (h.integrable j)
  choose V hV using fun j => exists_torusWeight h.measurable h.ac (h.square j)
  have hw (j) ψ (hψ : PeriodicTest ψ) :
      (∫ z, 1 * cellPartial j ψ (X z) ∂μ) = -(∫ z, H j z * ψ (X z) ∂μ) := by
    simpa only [one_mul] using h.parts j ψ hψ
  have hb := hk.density (hp.smooth_test n) (hp.smooth_nonneg h.measurable hi
    (fun _ => zero_le_one) n)
    (fun j => ((hV j).smooth_test n).integrable)
    (fun j => (hV j).smooth_nonneg h.measurable (h.square j) (fun _ => sq_nonneg _) n)
    (fun j x => by
      rw [hp.smooth_partial (hG j) h.measurable hi (h.integrable j) (hw j)]
      exact hp.score_sq (hG j) (hV j) h.measurable (h.integrable j) (h.square j) n x)
  rw [hp.smooth_mass h.measurable hi,integral_const,smul_eq_mul,mul_one] at hb
  simp only [scoreCost,fun j => (hV j).smooth_mass h.measurable (h.square j) n] at hb ⊢
  exact hb

end JabinWang
