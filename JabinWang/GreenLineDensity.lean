import JabinWang.GreenLinePotential

/-!
# Bounded occupation densities on a line or a point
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

variable {ν₁ ξ : Measure (Cell 1)}

theorem line_charge (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν μ : Measure (Cell 1)) [IsProbabilityMeasure ν]
      [IsFiniteMeasure μ], Transport ν μ σ B T → ∀ δ ∈ Ioc (0:ℝ) 1, ∀ c : Cell 1,
      (∫ y, charge δ (-1/2) (y+c) ∂μ) ≤ C := by
  let D := intensity σ * √3 + B * √(2*k^2)
  have hi := intensity_pos hσ
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨(2 * √3 + T*D) / intensity σ,by positivity,?_⟩
  intro ν μ _ _ h δ hδ c
  have hu := potential_test 1 hδ.1 (-1/2)
  have hx := (h.shift hu (potential_nonneg hδ _) c).1
  have hv := test_integrable μ ((charge_test 1 hδ.1 (-1/2)).shift c)
  have hb := integral_mono (hv.const_mul (intensity σ))
    ((lower_integrable μ σ B hu c).add (integrable_const D))
    (fun y => (line_test hσ hB hδ (y+c)).2)
  rw [integral_const_mul,integral_add' (lower_integrable μ σ B hu c) (integrable_const D),
    integral_const,smul_eq_mul] at hb
  have he := integral_mono (test_integrable ν (hu.shift c)) (integrable_const (2 * √3))
    (fun y => (line_test hσ hB hδ (y+c)).1)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at he
  rw [le_div_iff₀ hi,mul_comm]
  exact hb.trans (add_le_add (hx.trans he) (mul_le_mul_of_nonneg_right h.mass hd))

theorem line_density (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ν μ : Measure (Cell 1)) [IsProbabilityMeasure ν]
      [IsFiniteMeasure μ], μ ≪ torusVolume 1 → Transport ν μ σ B T →
        μ ≤ ENNReal.ofReal D • torusVolume 1 := by
  obtain ⟨C,hC,he⟩ := line_charge hσ hB hT
  let M := (1 + distanceFactor 1) ^ ((-3:ℝ)/2)
  have hf := factor_pos (by decide : 0 < 1)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨C/M,div_pos hC hm,?_⟩
  intro ν μ _ _ ha h
  refine domination ha fun x r hr => ?_
  let c := -x - offset 1
  have hs : r^2 ∈ Ioc (0:ℝ) 1 := ⟨sq_pos_of_pos hr.1,pow_le_one₀ hr.1.le hr.2⟩
  have hi := test_integrable μ ((charge_test 1 hs.1 (-1/2)).shift c)
  have hh : (closedBall x r).indicator (fun _ => M) ≤
      (fun y => r * charge (r^2) (-1/2) (y+c)) := by
    intro y
    by_cases hy : y ∈ closedBall x r
    · rw [indicator_of_mem hy]
      exact line_ball hr.1 hy
    rw [indicator_of_notMem hy]
    have := barrier_pos hs.1 (-1/2+2) (y+c)
    exact mul_nonneg hr.1.le (mul_nonneg (mul_nonneg (by norm_num) hs.1.le) this.le)
  have hx := integral_mono ((integrable_const _).indicator measurableSet_closedBall)
    (hi.const_mul _) hh
  rw [integral_indicator_const _ measurableSet_closedBall,smul_eq_mul,integral_const_mul] at hx
  have ht := hx.trans (mul_le_mul_of_nonneg_left (he ν μ h _ hs c) hr.1.le)
  rw [pow_one,div_mul_eq_mul_div,le_div_iff₀ hm]
  exact ht.trans (by nlinarith [mul_pos hC hr.1])

theorem small_density (hm : m ≤ 1) (hσ : 0 < σ) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ν μ : Measure (Cell m)) [IsProbabilityMeasure ν]
      [IsFiniteMeasure μ], μ ≪ torusVolume m → Transport ν μ σ B T →
        μ ≤ ENNReal.ofReal D • torusVolume m := by
  interval_cases m
  · refine ⟨T+1,by positivity,?_⟩
    intro ν μ _ _ ha h
    refine domination ha fun x r _ => ?_
    rw [pow_zero,mul_one]
    exact (measureReal_mono (subset_univ _)).trans (h.mass.trans (le_add_of_nonneg_right zero_le_one))
  exact line_density hσ hB hT

end Shear.Green

end

end JabinWang
