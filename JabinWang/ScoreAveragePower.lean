import JabinWang.ScoreAverageDerivative

/-!
# Contraction of weighted powers under smoothing and addition of a constant
-/

namespace JabinWang

open MeasureTheory Set Filter Finset Morrey FirstOrder
open scoped ENNReal NNReal Topology

namespace Inviscid

noncomputable section

variable {d n k : ℕ} {p v b : Cell d → ℝ} {s : Fin d → Cell d → ℝ} {M G c B ε : ℝ}

namespace ScoreSmoothing

theorem weighted_integrable (hp : Measurable p) (h0 : ∀ᵐ x ∂torusVolume d, 0 ≤ p x)
    (hg : ScoreGrowth (law p) s G) (hn : 0 < n) :
    Integrable (fun x => p x * scoreSum s x ^ n) (torusVolume d) := by
  have hm : MemLp (scoreSum s) n (law p) := (hg n hn).1
  have hi : Integrable (fun x => scoreSum s x ^ n) (law p) := by
    simpa only [Real.norm_eq_abs,fun x => abs_of_nonneg (scoreSum_nonneg s x)] using
      hm.integrable_norm_pow hn.ne'
  rw [law, integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  exact hi.congr (h0.mono fun _ hx => by simp only [ENNReal.toReal_ofReal hx,smul_eq_mul])

theorem weighted_integral (hp : Measurable p) (h0 : ∀ᵐ x ∂torusVolume d, 0 ≤ p x)
    (b : Cell d → ℝ) :
    (∫ x, b x ∂law p) = ∫ x, p x * b x ∂torusVolume d := by
  rw [law, integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (h0.mono fun _ hx => by
    simp only [ENNReal.toReal_ofReal hx,smul_eq_mul])

theorem power_pointwise (hw : TorusW11 p (fun j y => p y * s j y))
    (hp : Measurable p) (h0 : ∀ᵐ y ∂torusVolume d, 0 ≤ p y)
    (hg : ScoreGrowth (law p) s G) (he : 0 < ε) (hn : 0 < n) (k : ℕ) (x : Cell d) :
    shifted p k ε x * scoreSum (spatialScore (shifted p k ε)) x ^ n ≤
      average k (fun y => p y * scoreSum s y ^ n) x := by
  have hi := average_input hw.integrable k x
  have hj := average_input (weighted_integrable hp h0 hg zero_lt_one) k x
  have hk := average_input (weighted_integrable hp h0 hg hn) k x
  have hu := first_moment hw h0 he k x
  simp only [pow_one,← mul_assoc,average] at hj hk hu ⊢
  refine power_le hn (h0.mono fun _ hy => mul_nonneg (kernel_nonneg _ _) hy)
    (scoreSum_nonneg s) (scoreSum_nonneg _ _) hi hj hk ?_ hu
  rw [shifted,smooth_eq hw.integrable hw.periodic,average]
  exact le_add_of_nonneg_right he.le

theorem power_integral (hw : TorusW11 p (fun j y => p y * s j y))
    (hp : Measurable p) (h0 : ∀ᵐ y ∂torusVolume d, 0 ≤ p y)
    (hg : ScoreGrowth (law p) s G) (he : 0 < ε) (hn : 0 < n) (k : ℕ) :
    (∫ x, scoreSum (spatialScore (shifted p k ε)) x ^ n ∂law (shifted p k ε)) ≤
      ∫ y, scoreSum s y ^ n ∂law p := by
  have hl (x) := he.le.trans (shifted_lower hw h0 k ε x)
  have hm : Measurable (shifted p k ε) :=
    (smoothSeq_smooth hw.locally_integrable k).continuous.measurable.add_const _
  have hi := weighted_integrable hp h0 hg hn
  rw [weighted_integral hm (ae_of_all _ hl),weighted_integral hp h0]
  exact (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hl x)
      (pow_nonneg (scoreSum_nonneg _ _) _)) (average_integrable hi k)
      (ae_of_all _ (power_pointwise hw hp h0 hg he hn k))).trans_eq (average_mass hi k)

end ScoreSmoothing

end
end Inviscid
end JabinWang
