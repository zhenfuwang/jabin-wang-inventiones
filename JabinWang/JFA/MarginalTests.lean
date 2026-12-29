import JabinWang.JFA.Selection

/-!
# Convergence of marginal observables

The test can be any bounded measurable function of the selected
particles. This includes the distributional convergence discussed
after (1.10). Both labels and observation time can vary with N.
-/

namespace JabinWang.JFA
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section


variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SigmaFinite m]
  {N k : ℕ} {p : (Fin N → Z) → ℝ} {q : Z → ℝ} {φ : (Fin k → Z) → ℝ}

theorem selection_error (hp : Density (iid m N) p) (hq : Density m q)
    (a : Fin k ↪ Fin N) (hm : Measurable φ) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ z, |φ z| ≤ C) :
    ENNReal.ofReal |(∫ z, φ (z ∘ a) ∂lawOfDensity (iid m N) p) -
      ∫ y, φ y ∂iid (lawOfDensity m q) k| ≤ ENNReal.ofReal C * marginalError m k p q := by
  have hφ : BoundedObservable φ := ⟨hm,C,hb⟩
  have hi := (hp.marginal a).integrable
  have hj := (hq.tensor k).integrable
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (marginal_le_error a) (zero_le _))
  rw [hp.selection a hφ,(hp.marginal a).integral,← hq.tensor_law,(hq.tensor k).integral,
    ← integral_sub (hφ.weighted hi) (hφ.weighted hj),eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm (hi.sub hj),
    ← ENNReal.ofReal_mul hc,← integral_const_mul,← Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal ((norm_integral_le_integral_norm _).trans
    (integral_mono ((hφ.weighted hi).sub (hφ.weighted hj)).norm
      ((hi.sub hj).norm.const_mul C) fun y => ?_))
  simp only [Pi.sub_apply,← sub_mul,Real.norm_eq_abs,abs_mul]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)

variable {T : ℝ} {P : ∀ n : ℕ, ℝ → (Fin n → Z) → ℝ} {Q : ℝ → Z → ℝ}

theorem Chaos.test_limit (h : Chaos m P Q T)
    (hp : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, Density (iid m n) (P n t))
    (hq : ∀ t ∈ Icc 0 T, Density m (Q t))
    (he : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ExchangeableDensity m (P n t))
    (hk : 0 < k) (hφ : BoundedObservable φ) :
    Tendsto (fun n => ⨆ t ∈ Icc 0 T, ⨆ a : Fin k ↪ Fin n,
      ENNReal.ofReal |(∫ z, φ (z ∘ a) ∂lawOfDensity (iid m n) (P n t)) -
        ∫ y, φ y ∂iid (laws m Q t) k|) atTop (𝓝 0) := by
  obtain ⟨C,hb⟩ := hφ.bounded
  have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |C|) (h.fixed he k hk)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hp] with n hn
  refine iSup₂_le fun t ht => iSup_le fun a => ?_
  exact (selection_error (hn t ht) (hq t ht) a hφ.measurable (abs_nonneg C)
    (fun y => (hb y).trans (le_abs_self C))).trans
    (mul_le_mul_of_nonneg_left (le_iSup₂_of_le t ht le_rfl) (zero_le _))


end
end JabinWang.JFA
