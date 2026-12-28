import JabinWang.EntropySeriesCost

/-!
# A weight with small entropy and infinite first moment
-/

namespace JabinWang

open MeasureTheory Filter Real Set
open scoped ENNReal Topology

noncomputable section

namespace EntropyTests

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g p q : X → ℝ}
  {t a b ε : ℝ} {v : ℕ → X → ℝ}

def augmented (v : ℕ → X → ℝ) (x : X) := 1 + total v x

namespace Series

variable (h : Series μ g a v)
include h

theorem one_le (x : X) : 1 ≤ augmented v x := le_add_of_nonneg_right (h.density.total_nonneg x)

theorem augmented_measurable : Measurable (augmented v) :=
  measurable_const.add h.density.total_measurable

theorem cost_diverges : ¬ Integrable (fun x => augmented v x * g x) μ := by
  intro hi
  obtain ⟨n,hn⟩ := exists_nat_gt (∫ x, augmented v x * g x ∂μ)
  have hu (j : ℕ) (_ : j ∈ Finset.range n) := (h.block j).product
  have hd := integral_mono (integrable_finset_sum _ hu) hi fun x => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((h.density.le n x).trans
      (le_add_of_nonneg_left zero_le_one)) (h.nonneg x)
  rw [integral_finset_sum _ hu] at hd
  simp only [(h.block _).unit,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hd
  exact hn.not_ge hd

theorem entropy_bound (x : X) :
    augmented v x * log (augmented v x) ≤
      total v x + total (costPart g a v) x + a * augmented v x := by
  have hq := zero_lt_one.trans_le (h.one_le x)
  have hh := h.log_bound x hq
  have hl := Real.log_le_sub_one_of_pos hq
  unfold augmented at *
  linarith

variable [IsProbabilityMeasure μ]

theorem augmented_integrable : Integrable (augmented v) μ :=
  (integrable_const _).add h.density.total_integral.1

theorem augmented_mass : (∫ x, augmented v x ∂μ) ∈ Icc 1 (1+a) := by
  unfold augmented
  rw [integral_add (integrable_const _) h.density.total_integral.1,integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  exact ⟨le_add_of_nonneg_right (integral_nonneg h.density.total_nonneg),
    add_le_add le_rfl h.density.total_integral.2⟩

theorem augmented_entropy : Integrable (fun x => augmented v x * log (augmented v x)) μ ∧
    (∫ x, augmented v x * log (augmented v x) ∂μ) ≤ 4*a := by
  have hi := h.density.total_integral.1
  have hj := h.cost.total_integral.1
  have hk := h.augmented_integrable.const_mul a
  have hu : Integrable (fun x => augmented v x * log (augmented v x)) μ := by
    refine ((hi.add hj).add hk).mono'
      (h.augmented_measurable.mul h.augmented_measurable.log).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (h.one_le x))
      (Real.log_nonneg (h.one_le x)))]
    exact h.entropy_bound x
  refine ⟨hu, (integral_mono hu ((hi.add hj).add hk) h.entropy_bound).trans ?_⟩
  rw [integral_add' (hi.add hj) hk,integral_add' hi hj,integral_const_mul]
  have he := mul_le_mul_of_nonneg_left
    (h.augmented_mass.2.trans (show 1+a ≤ 2 by linarith [h.small])) h.positive.le
  linarith only [he,h.density.total_integral.2,h.cost.total_integral.2]

end Series

end EntropyTests

end

end JabinWang
