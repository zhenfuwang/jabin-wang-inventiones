import JabinWang.PairTranslation
import JabinWang.SobolevEmbedding

/-!
# Translation estimates from a marginal score

For a smooth periodic observable, a translation changes its expectation
by at most its supremum norm times the translation length and the sum of
the first absolute moments of the score components. The estimate also
controls the error made by one spatial smoothing.
-/

namespace JabinWang
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Ω → Cell d} {u : Fin d → Ω → ℝ} {g : Cell d → ℝ} {B : ℝ}

/-- The total variation bound provided by the coordinate scores. -/
noncomputable def scoreVariation (μ : Measure Ω) (u : Fin d → Ω → ℝ) : ℝ :=
  ∑ j, ∫ z, ‖u j z‖ ∂μ

theorem scoreVariation_nonneg (μ : Measure Ω) (u : Fin d → Ω → ℝ) :
    0 ≤ scoreVariation μ u :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

theorem SpatialScore.translation_bound (hs : SpatialScore μ X u) (hx : Measurable X)
    (hi : ∀ j, Integrable (u j) μ) (hg : PeriodicTest g) (hb : ∀ x, ‖g x‖ ≤ B)
    (y : Cell d) :
    dist (∫ z, g (X z + y) ∂μ) (∫ z, g (X z) ∂μ) ≤ scoreVariation μ u * B * ‖y‖ := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  haveI : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let f := fun (z : Ω) (t : ℝ) => ∑ j, y j * cellPartial j g (X z + t • y)
  have hF : Integrable (Function.uncurry f) (μ.prod ν) := by
    have ht : Measurable (fun z : Ω × ℝ => X z.1 + z.2 • y) :=
      (hx.comp measurable_fst).add (measurable_snd.smul_const y)
    exact integrable_finset_sum _ fun j _ =>
      (((hg.partial j).memLp_comp _ ht).integrable le_top).const_mul (y j)
  have he (t : ℝ) : ‖∫ z, f z t ∂μ‖ ≤ scoreVariation μ u * B * ‖y‖ := by
    have hd (j : Fin d) : Integrable (fun z => cellPartial j g (X z + t • y)) μ :=
      ((hg.partial j).memLp_comp μ (hx.add_const _)).integrable le_top
    rw [show (∫ z, f z t ∂μ) = ∑ j, ∫ z, y j * cellPartial j g (X z + t • y) ∂μ from
      integral_finset_sum _ (fun j _ => (hd j).const_mul _)]
    rw [scoreVariation, Finset.sum_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have ht := hs j _ (hg.shift (t • y))
    rw [cellPartial_shift] at ht
    rw [integral_const_mul, ht, norm_mul, norm_neg, mul_comm ‖y j‖]
    refine mul_le_mul ?_ (norm_le_pi_norm y j) (norm_nonneg _)
      (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) ((norm_nonneg _).trans (hb 0)))
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hi j).norm.mul_const B) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  rw [dist_eq_norm, ← integral_sub (((hg.shift y).memLp_comp μ hx).integrable le_top)
    ((hg.memLp_comp μ hx).integrable le_top)]
  have hswap : (∫ z, g (X z + y) - g (X z) ∂μ) = ∫ t, ∫ z, f z t ∂μ ∂ν := by
    refine Eq.trans ?_ (integral_integral_swap hF)
    exact integral_congr_ae (ae_of_all _ fun z =>
      (PeriodicPrimitive.line_identity hg (X z) y).symm)
  rw [hswap]
  refine (norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ he)).trans_eq ?_
  rw [integral_const, measureReal_univ_eq_one, one_smul]

theorem SpatialScore.smoothing_bound (hs : SpatialScore μ X u) (hx : Measurable X)
    (hi : ∀ j, Integrable (u j) μ) (hg : PeriodicTest g) (hb : ∀ x, ‖g x‖ ≤ B)
    (n : ℕ) :
    dist (∫ z, smoothSeq volume g n (X z) ∂μ) (∫ z, g (X z) ∂μ) ≤
      scoreVariation μ u * B * (smallBump (Cell d) n).rOut := by
  let φ := smallBump (Cell d) n
  let f := fun y : Cell d => ∫ z, g (X z + y) ∂μ
  have hfm : Measurable (Function.uncurry (fun y z => g (X z + y))) :=
    hg.1.continuous.measurable.comp ((hx.comp measurable_snd).add measurable_fst)
  have hm : Measurable f := hfm.stronglyMeasurable.integral_prod_right.measurable
  have hF : Integrable (fun z => φ.normed volume z.2 * g (X z.1 - z.2)) (μ.prod volume) :=
    (φ.integrable_normed.comp_snd μ).mul_of_top_left (hg.memLp_comp _
      ((hx.comp measurable_fst).sub measurable_snd))
  have he : (∫ z, smoothSeq volume g n (X z) ∂μ) = smoothSeq volume f n 0 := by
    refine Eq.trans (integral_integral_swap hF) ?_
    rw [smoothSeq, mollify, convolution_def]
    simp only [f, integral_const_mul, lsmul_apply, smul_eq_mul, sub_eq_add_neg, zero_add]
  rw [he, show (∫ z, g (X z) ∂μ) = f 0 by simp [f]]
  refine φ.dist_normed_convolution_le hm.aestronglyMeasurable (fun y hy => ?_)
  have hB := (norm_nonneg _).trans (hb 0)
  simp only [f, add_zero]
  exact (hs.translation_bound hx hi hg hb y).trans
    (mul_le_mul_of_nonneg_left (by simpa using (Metric.mem_ball.mp hy).le)
      (mul_nonneg (scoreVariation_nonneg μ u) hB))

end JabinWang
