import JabinWang.GreenProfileLaw

/-!
# Two-sided bounds for normalized probes and potential averages
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

open Metric Concentration

variable {n k : ℕ}

theorem source_comparison (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ A C D : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ (ν μ : Measure (Cell m)) [IsProbabilityMeasure ν] [IsFiniteMeasure μ],
        Transport ν μ σ B T → ∀ n c,
          probe μ (scale n) c / mass m n ≤ A + C * start ν (scale n) c ∧
          start ν (scale n) c ≤ A + D * (probe μ (scale n) c / mass m n) := by
  obtain ⟨M,hM,hu⟩ := mass_upper hm
  obtain ⟨R,hR,hr⟩ := charge_estimate hm hσ hB hT
  have hi := intensity_pos hσ
  let L := floorMass m * intensity σ
  have hl : 0 < L := mul_pos (floorMass_pos hm) hi
  refine ⟨R/L+R,2/L,2*intensity σ*M,by positivity,by positivity,by positivity,?_⟩
  intro ν μ _ _ h n c
  have hp := probe_nonneg hm μ (scale_mem n).1 c
  obtain ⟨h₁,h₂⟩ := hr _ _ h _ (scale_mem n) c
  constructor
  · have he : probe μ (scale n) c / mass m n * L ≤ intensity σ * probe μ (scale n) c := by
      refine (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hp (floorMass_pos hm) (mass_ge hm n)) hl.le).trans_eq ?_
      unfold L
      field_simp [(floorMass_pos hm).ne']
    rw [div_mul_eq_mul_div,add_right_comm,← add_div]
    exact le_add_of_le_of_nonneg ((le_div_iff₀ hl).mpr (he.trans (h₁.trans_eq (add_comm _ _)))) hR
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu n)
    (show 0 ≤ 2 * intensity σ by positivity)) (div_nonneg hp (mass_pos hm n).le)
  rw [mul_assoc (2 * intensity σ),mul_div_cancel₀ _ (mass_pos hm n).ne'] at he
  linarith only [h₂,he,div_nonneg hR hl.le]

variable [IsFiniteMeasure ν] [IsFiniteMeasure μ]

theorem probe_to_mean (hu : PeriodicTest u) (hn : ∀ y, 0 ≤ u y) (n : ℕ)
    (h : ∀ c, probe μ (scale n) c / mass m n ≤ A + C * start ν (scale n) c) :
    (∫ y, blur n u y ∂μ) ≤ A * (∫ y, u y ∂torusVolume m) +
      C * (∫ y, mean ν n y * u y ∂torusVolume m) := by
  obtain ⟨hi,he⟩ := probe_integral hu n μ
  have hv := hu.reflect (-offset m)
  have hj := hv.integrable_mul_right (start_integrable ν n)
  rw [← he,← integral_cell_sub hu.2 (-offset m),← start_dual ν n hu,← integral_const_mul,
    ← integral_const_mul C,← integral_add' (hv.integrable.const_mul _) (hj.const_mul _)]
  refine integral_mono hi ((hv.integrable.const_mul _).add (hj.const_mul _)) fun c => ?_
  exact (mul_le_mul_of_nonneg_left (h c) (hn _)).trans_eq (by simp only [Pi.add_apply]; ring)

theorem mean_to_probe (hu : PeriodicTest u) (hn : ∀ y, 0 ≤ u y) (n : ℕ)
    (h : ∀ c, start ν (scale n) c ≤ A + D * (probe μ (scale n) c / mass m n)) :
    (∫ y, mean ν n y * u y ∂torusVolume m) ≤ A * (∫ y, u y ∂torusVolume m) +
      D * (∫ y, blur n u y ∂μ) := by
  obtain ⟨hi,he⟩ := probe_integral hu n μ
  have hv := hu.reflect (-offset m)
  have hj := hv.integrable_mul_right (start_integrable ν n)
  rw [← he,← integral_cell_sub hu.2 (-offset m),← start_dual ν n hu,← integral_const_mul,
    ← integral_const_mul D,← integral_add' (hv.integrable.const_mul _) (hi.const_mul _)]
  refine integral_mono hj ((hv.integrable.const_mul _).add (hi.const_mul _)) fun c => ?_
  exact (mul_le_mul_of_nonneg_right (h c) (hn _)).trans_eq (by simp only [Pi.add_apply]; ring)

end Shear.Green

end

end JabinWang
