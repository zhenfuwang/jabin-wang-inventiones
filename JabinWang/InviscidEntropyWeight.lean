import JabinWang.InviscidEntropy
import JabinWang.InviscidSlab

/-!
# Space-time entropy at nonnegative diffusivity

Inequality (15) controls the mass of the nonnegative function
`ρ log ρ + 1` on each good slice. Integrating over time gives the
entropy hypothesis for weighted approximation, including at zero
particle diffusivity. We retain the supplied density on the slab.
-/

namespace JabinWang.Inviscid
open MeasureTheory Set
open scoped ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {e : Fin d → E} {F : Cell d → E}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {f D : Cell d → ℝ} {τ s t L : ℝ}

structure EntropyWeight (ρ : ℝ → (Fin N → Cell d) → ℝ) (t : ℝ) : Prop
    extends ProbabilityData ρ t where
  entropy : Integrable (fun z => ρ z.1 z.2 * Real.log (ρ z.1 z.2))
    (configurationMeasure (torusVolume d) N t)

theorem EnergyPath.weight (h : EnergyPath ρ w f D τ t) (hτ : 0 ≤ τ)
    (hF : BoundedDivergence F f e) (hm : Measurable D) (hb : ∀ x, |D x| ≤ L) (hz : D 0 = 0)
    (h0 : absoluteKL (jointVolume N d) (ρ 0) ≠ ∞) : EntropyWeight ρ t := by
  have hL := (abs_nonneg _).trans (hb 0)
  have hV : 0 ≤ divergenceSize f := ENNReal.toReal_nonneg
  let C := absoluteKL (jointVolume N d) (ρ 0) + ENNReal.ofReal (N * t * (divergenceSize f + L))
  have hC : C ≠ ∞ := ENNReal.add_ne_top.mpr ⟨h0, ENNReal.ofReal_ne_top⟩
  have hu : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      absoluteKL (jointVolume N d) (ρ s) ≤ C := by
    filter_upwards [h.estimate15 hτ hF hm hb hz, ae_restrict_mem measurableSet_Icc] with s hs hst
    exact (le_add_right le_rfl).trans (hs.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst.2 (Nat.cast_nonneg _))
        (add_nonneg hV hL)))))
  let a := fun z : ℝ × (Fin N → Cell d) => ρ z.1 z.2 * Real.log (ρ z.1 z.2) + 1
  have hi : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      Integrable (fun x => a (s,x)) (jointVolume N d) ∧
        (∫ x, ‖a (s,x)‖ ∂jointVolume N d) ≤ C.toReal + 1 := by
    filter_upwards [hu, h.probability] with s hs hp
    have hf := absoluteKL_formula hp.1 hp.2
    have he := hf.1.mp (ne_top_of_le_ne_top hC hs)
    refine ⟨he.add (integrable_const _), ?_⟩
    have hn : ∀ᵐ x ∂jointVolume N d, ‖a (s,x)‖ = a (s,x) := by
      filter_upwards [hp.1] with x hx
      exact Real.norm_of_nonneg (hx.trans (sub_nonneg.mp (InformationTheory.klFun_nonneg hx)))
    rw [integral_congr_ae hn]
    unfold a
    rw [integral_add he (integrable_const _), integral_const, measureReal_univ_eq_one,
      one_smul, ← hf.2]
    exact add_le_add (ENNReal.toReal_mono hC hs) le_rfl
  have ha : Measurable a := (h.measurable.mul h.measurable.log).add measurable_const
  have hj : Integrable a (configurationMeasure (torusVolume d) N t) := by
    rw [configurationMeasure, restrict_Ioc_eq_restrict_Icc]
    refine (integrable_prod_iff ha.aestronglyMeasurable).mpr ⟨hi.mono fun _ hx => hx.1, ?_⟩
    refine Integrable.of_bound ha.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (C.toReal + 1) ?_
    filter_upwards [hi] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hs.2
  refine ⟨h.toProbabilityData, ?_⟩
  simpa only [Pi.sub_def, a, add_sub_cancel_right] using hj.sub (integrable_const (1 : ℝ))

theorem EntropyWeight.prefix (h : EntropyWeight ρ t) (hs : s ≤ t) : EntropyWeight ρ s := by
  refine ⟨probability_prefix h.toProbabilityData hs, h.entropy.mono_measure ?_⟩
  unfold configurationMeasure
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_mono (prod_mono (Ioc_subset_Ioc_right hs) (Subset.refl _)) le_rfl

end JabinWang.Inviscid
