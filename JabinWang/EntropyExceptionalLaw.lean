import JabinWang.EntropyExceptionalWeight
import JabinWang.DensityKL

/-!
# Strictly positive laws with arbitrarily small entropy and infinite cost
-/

namespace JabinWang

open MeasureTheory Filter Real Set
open scoped ENNReal Topology

noncomputable section

namespace EntropyTests

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g p q : X → ℝ}
  {t a b ε : ℝ} {v : ℕ → X → ℝ}

variable [IsProbabilityMeasure μ]

/-- The normalization preserves divergence of the observable integral.
The fixed additive constant gives a lower bound close to one. -/
theorem Series.exceptional (h : Series μ g a v) :
    ∃ p : X → ℝ, Measurable p ∧ (∀ x, (1+a)⁻¹ ≤ p x) ∧
      FiniteEntropyDensity μ p ∧ absoluteKL μ p ≤ ENNReal.ofReal (4*a) ∧
      ¬ Integrable (fun x => p x * g x) μ := by
  let u := augmented v
  let Z := ∫ x, u x ∂μ
  have hZ : 1 ≤ Z := h.augmented_mass.1
  have hZ' : 0 < Z := zero_lt_one.trans_le hZ
  have hu (x) : 0 < u x := zero_lt_one.trans_le (h.one_le x)
  let p := fun x => u x / Z
  have hm : Measurable p := h.augmented_measurable.div_const _
  have hn (x) : 0 ≤ p x := div_nonneg (hu x).le hZ'.le
  have hl (x) : (1+a)⁻¹ ≤ p x := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_left zero_le_one hZ' h.augmented_mass.2).trans
      (div_le_div_of_nonneg_right (h.one_le x) hZ'.le)
  have hp : (∫ x, p x ∂μ) = 1 := by
    unfold p
    rw [integral_div]
    exact div_self hZ'.ne'
  have he : (fun x => p x * log (p x)) =
      fun x => (u x * log (u x) - u x * log Z) / Z := by
    funext x
    rw [show p x = u x / Z from rfl,log_div (hu x).ne' hZ'.ne']
    ring
  have hh := h.augmented_entropy
  have hi : Integrable (fun x => p x * log (p x)) μ := by
    rw [he]
    exact (hh.1.sub (h.augmented_integrable.mul_const _)).div_const _
  have hs : FiniteEntropyDensity μ p := ⟨ae_of_all _ hn,hp,hi⟩
  refine ⟨p,hm,hl,hs,?_,?_⟩
  · obtain ⟨hfin,hval⟩ := absoluteKL_formula hs.nonneg hs.mass
    rw [← ENNReal.ofReal_toReal (hfin.mpr hi),hval,he,integral_div,
      integral_sub hh.1 (h.augmented_integrable.mul_const _),integral_mul_const]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hZ').mpr ?_)
    have hu' : 0 ≤ Z * log Z := mul_nonneg hZ'.le (Real.log_nonneg hZ)
    exact ((sub_le_self _ hu').trans hh.2).trans
      (le_mul_of_one_le_right (mul_nonneg (by norm_num) h.positive.le) hZ)
  intro hg
  apply h.cost_diverges
  refine (hg.const_mul Z).congr (ae_of_all _ fun x => ?_)
  change Z * (u x / Z * g x) = u x * g x
  rw [← mul_assoc,mul_div_cancel₀ _ hZ'.ne']

theorem exceptional_density (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable g μ) (ha : 0 < a) (ha' : a ≤ 1)
    (h : ∀ t : ℝ, 0 < t → ¬ Integrable (fun x => exp (t * g x)) μ) :
    ∃ p : X → ℝ, Measurable p ∧ (∀ x, (1+a)⁻¹ ≤ p x) ∧
      FiniteEntropyDensity μ p ∧ absoluteKL μ p ≤ ENNReal.ofReal (4*a) ∧
      ¬ Integrable (fun x => p x * g x) μ := by
  choose v hv using fun n => block_exists hg hi (share_pos ha n)
    ((share_le ha n).trans ha') (h _ (share_pos ha n))
  exact (show Series μ g a v from ⟨ha,ha',hg,hn,hv⟩).exceptional

end EntropyTests

end

end JabinWang
