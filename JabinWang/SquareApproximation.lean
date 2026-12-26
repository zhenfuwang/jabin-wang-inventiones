import JabinWang.EntropyWeightedLimit
import JabinWang.SobolevAverage

/-!
# Weighted averages with a uniform second moment

A uniform bound on second moments gives strong L¹ convergence from
almost-everywhere convergence. Normalized nonnegative averaging preserves
the same bound whenever it holds for almost every member of the family.
-/

namespace JabinWang
open MeasureTheory Filter
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {C : ℝ}

/-- A real bound on the second moment, including its finiteness. -/
def SquareBound (μ : Measure Ω) (f : Ω → ℝ) (C : ℝ) : Prop :=
  Integrable (fun z => f z ^ 2) μ ∧ (∫ z, f z ^ 2 ∂μ) ≤ C

theorem SquareBound.integrable [IsFiniteMeasure μ] (hf : SquareBound μ f C)
    (hm : Measurable f) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf.1).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  change ‖f z‖ ≤ 1 + f z ^ 2
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f z| - 1), sq_abs (f z)]

theorem LpApproximation.of_square [IsFiniteMeasure μ] {g : ℕ → Ω → ℝ}
    (hg : ∀ n, Measurable (g n)) (hb : ∀ n, SquareBound μ (g n) C)
    (hi : Integrable f μ) (hl : ∀ᵐ z ∂μ, Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    LpApproximation μ 1 g f := by
  have hgi (n) := (hb n).integrable (hg n)
  refine ⟨fun n => memLp_one_iff_integrable.mpr (hgi n), memLp_one_iff_integrable.mpr hi, ?_⟩
  have ht : Tendsto (fun n => ∫ z, ‖g n z - f z‖ ∂μ) atTop (𝓝 0) := by
    refine tendsto_integral_cutoff (u := fun n z => ‖g n z - f z‖)
      (b := fun n z => g n z ^ 2) (fun n => ((hgi n).sub hi).norm) (fun _ _ => norm_nonneg _)
      ?_ (fun n => (hb n).1) (fun n z => sq_nonneg _) (fun n => (hb n).2) ?_
    · filter_upwards [hl] with z hz
      simpa using (hz.sub_const (f z)).norm
    · intro δ hδ
      refine ⟨_, (integrable_const δ⁻¹).add hi.norm, fun n => ae_of_all _ fun z => ?_⟩
      refine (norm_sub_le _ _).trans ?_
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have h : |g n z| ≤ δ⁻¹ + g n z ^ 2 * δ := by
        apply (mul_le_mul_iff_left₀ hδ).mp
        rw [add_mul, inv_mul_cancel₀ hδ.ne']
        nlinarith [sq_nonneg (δ * |g n z| - 1), sq_abs (g n z),
          mul_nonneg hδ.le (abs_nonneg (g n z)), congrArg (δ ^ 2 * ·) (sq_abs (g n z))]
      linarith
  have ha := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [ENNReal.ofReal_zero] at ha
  refine ha.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
    ((hgi n).sub hi)]
  rfl

variable {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} [IsFiniteMeasure μ] [SFinite ν]
  {w : Λ → ℝ} {F : Ω → Λ → ℝ}

/-- Jensen followed by Fubini for the square of a weighted average. -/
theorem SquareBound.average (hw : ∀ y, 0 ≤ w y) (hm : Measurable w)
    (hi : Integrable w ν) (h1 : ∫ y, w y ∂ν = 1)
    (hF : Measurable (Function.uncurry F))
    (hb : ∀ᵐ y ∂ν, SquareBound μ (fun z => F z y) C) :
    SquareBound μ (fun z => ∫ y, w y * F z y ∂ν) C := by
  let A := fun z y => w y * (F z y) ^ 2
  have hA : Measurable (Function.uncurry A) :=
    (hm.comp measurable_snd).mul (hF.pow_const 2)
  have ha (z y) : 0 ≤ A z y := mul_nonneg (hw y) (sq_nonneg _)
  have he : ∀ᵐ y ∂ν, (∫ z, A z y ∂μ) ≤ w y * C := by
    filter_upwards [hb] with y hy
    rw [show (∫ z, A z y ∂μ) = w y * ∫ z, (F z y) ^ 2 ∂μ from integral_const_mul _ _]
    exact mul_le_mul_of_nonneg_left hy.2 (hw y)
  have hAi : Integrable (Function.uncurry A) (μ.prod ν) := by
    refine (integrable_prod_iff' hA.aestronglyMeasurable).mpr
      ⟨hb.mono fun y hy => hy.1.const_mul (w y), ?_⟩
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (ha _ _)]
    refine (hi.mul_const C).mono' hA.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun z => ha z y)]
    exact hy
  have hh : ∀ᵐ z ∂μ, (∫ y, w y * F z y ∂ν) ^ 2 ≤ ∫ y, A z y ∂ν := by
    filter_upwards [hAi.prod_right_ae] with z hz
    have hf : Integrable (fun y => w y * F z y) ν := by
      refine (hi.add hz).mono' (hm.mul hF.of_uncurry_left).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      change ‖w y * F z y‖ ≤ w y + w y * (F z y) ^ 2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw y)]
      have h : |F z y| ≤ 1 + (F z y) ^ 2 := by
        nlinarith [sq_nonneg (|F z y| - 1), sq_abs (F z y)]
      simpa [mul_add] using mul_le_mul_of_nonneg_left h (hw y)
    have hh := abs_integral_pow_le (f := F z) 1 hw hi h1 hf (by simpa [sq_abs, A] using hz)
    simpa only [Nat.reduceAdd, sq_abs, A] using hh
  have hma : Measurable (Function.uncurry fun z y => w y * F z y) :=
    (hm.comp measurable_snd).mul hF
  have hsi : Integrable (fun z => (∫ y, w y * F z y ∂ν) ^ 2) μ := by
    refine hAi.integral_prod_left.mono'
      (hma.stronglyMeasurable.integral_prod_right.measurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hh] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  refine ⟨hsi, (integral_mono_ae hsi hAi.integral_prod_left hh).trans ?_⟩
  simp only [Function.uncurry_apply_pair]
  rw [integral_integral_swap hAi]
  refine (integral_mono_ae hAi.integral_prod_right (hi.mul_const C) he).trans_eq ?_
  rw [integral_mul_const, h1, one_mul]

end JabinWang
