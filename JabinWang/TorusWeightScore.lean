import JabinWang.SmoothTorusWeight
import JabinWang.FisherL1

/-!
# Cauchy Schwarz for the score of a mollified law
-/

namespace JabinWang

open MeasureTheory Real Filter Set Finset
open scoped ENNReal Topology ContDiff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Cell d} {b H : Ω → ℝ} {p g f k : Cell d → ℝ} {C : ℝ}

theorem score_cauchy {u : Ω → ℝ} (hu : ∀ z, 0 ≤ u z)
    (hi : Integrable u μ) (hj : Integrable (fun z => H z ^ 2 * u z) μ) :
    (∫ z, H z * u z ∂μ) ^ 2 ≤ (∫ z, u z ∂μ) * (∫ z, H z ^ 2 * u z ∂μ) := by
  have hn (z) := mul_nonneg (sq_nonneg (H z)) (hu z)
  have h := integral_sqrt_mul_sqrt_le hi hj (ae_of_all _ hu) (ae_of_all _ hn)
  have he (z) : √(u z) * √(H z ^ 2 * u z) = |H z * u z| := by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg (hu z),
      mul_left_comm,Real.mul_self_sqrt (hu z)]
  simp only [he] at h
  have hb := pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs.trans h) 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg hu),Real.sq_sqrt (integral_nonneg hn)] at hb

theorem TorusWeight.score_sq [IsFiniteMeasure μ]
    (h : TorusWeight μ X (fun _ => 1) p) (hg : TorusWeight μ X H g)
    (hf : TorusWeight μ X (fun z => H z ^ 2) f)
    (hx : Measurable X) (hh : Integrable H μ) (hi : Integrable (fun z => H z ^ 2) μ)
    (n : ℕ) (y : Cell d) :
    smoothSeq volume g n y ^ 2 ≤ smoothSeq volume p n y * smoothSeq volume f n y := by
  let u := fun z => torusMollifier d n (X z - y)
  have hm : Measurable u := (torusMollifier_test d n).1.continuous.measurable.comp
    (hx.sub measurable_const)
  have hn (z) : 0 ≤ u z := tsum_nonneg fun _ => (smallBump (Cell d) n).nonneg_normed _
  obtain ⟨C,hC⟩ := (torusMollifier_test d n).bounded
  have hb : MemLp u ∞ μ := MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  rw [hg.smooth_value hx hh,h.smooth_value hx (integrable_const _),hf.smooth_value hx hi]
  simp only [one_mul]
  exact score_cauchy hn (hb.integrable (by simp)) (hi.mul_of_top_left hb)

end JabinWang
