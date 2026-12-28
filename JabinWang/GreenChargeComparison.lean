import JabinWang.GreenChargeEstimate

/-!
# Uniform comparison of occupation charges with the same starting law
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Shear
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear.Green

variable {m : ℕ} {a b r s t δ A B C D ε σ T : ℝ} {u v : Cell m → ℝ}

variable {ν μ τ : Measure (Cell m)} {c : Cell m}

theorem charge_estimate (hm : 1 < m) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ν μ : Measure (Cell m)) [IsProbabilityMeasure ν] [IsFiniteMeasure μ],
      Transport ν μ σ B T → ∀ δ ∈ Ioc (0:ℝ) 1, ∀ c : Cell m,
        intensity σ * probe μ δ c ≤ 2 * start ν δ c + D ∧
        start ν δ c ≤ 2 * intensity σ * probe μ δ c + D := by
  obtain ⟨M,hM,ha⟩ := bulk_estimate hm hσ hB hT
  let ε := (1/2) / (M+1)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * M ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨C,hC,hb⟩ := charge_error hm hσ hB hT hε
  refine ⟨2*C+1,by positivity,?_⟩
  intro ν μ _ _ h δ hδ c
  have hi := start_nonneg ν hδ c
  have hh := mul_le_mul_of_nonneg_left (ha ν μ h δ hδ c) hε.le
  rw [← mul_assoc] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_right he (add_nonneg zero_le_one hi))
  obtain ⟨hl,hr⟩ := hb ν μ h δ hδ c
  constructor
  · linarith only [hl,hu,hi,hC]
  linarith only [hr,hu]

/-- Different time horizons, diffusion coefficients and bounded
transverse velocities are allowed. Neither the starting probability
nor either occupation measure enters the choice of the constant. -/
theorem charge_comparison {σ' B' T' : ℝ} (hm : 1 < m)
    (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hσ' : 0 < σ') (hB' : 0 ≤ B') (hT' : 0 ≤ T') :
    ∃ D : ℝ, 0 < D ∧ ∀ (ν μ τ : Measure (Cell m))
      [IsProbabilityMeasure ν] [IsFiniteMeasure μ] [IsFiniteMeasure τ],
      Transport ν μ σ B T → Transport ν τ σ' B' T' →
      ∀ δ ∈ Ioc (0:ℝ) 1, ∀ c : Cell m, probe μ δ c ≤ D * (1 + probe τ δ c) := by
  obtain ⟨C,hC,ha⟩ := charge_estimate hm hσ hB hT
  obtain ⟨C',hC',hb⟩ := charge_estimate hm hσ' hB' hT'
  have hi := intensity_pos hσ
  have hj := intensity_pos hσ'
  refine ⟨(C + 2*C' + 4*intensity σ') / intensity σ,by positivity,?_⟩
  intro ν μ τ _ _ _ h h' δ hδ c
  have hl := (ha ν μ h δ hδ c).1
  have hr := (hb ν τ h' δ hδ c).2
  rw [div_mul_eq_mul_div,le_div_iff₀ hi]
  have hp := probe_nonneg hm τ hδ.1 c
  linarith only [hl,hr,hj,mul_nonneg (by positivity : 0 ≤ C+2*C') hp]

end Shear.Green

end

end JabinWang
