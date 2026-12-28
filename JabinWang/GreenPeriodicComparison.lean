import JabinWang.GreenDuality

/-!
# Transfer from regularized charges to all smooth nonnegative periodic tests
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

theorem normalized_comparison (hm : 1 < m) (hD : 0 ≤ D)
    (h : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ c, probe μ δ c ≤ D * (1 + probe τ δ c)) (n : ℕ) (c : Cell m) :
    probe μ (scale n) c / mass m n ≤
      D / floorMass m + D * (probe τ (scale n) c / mass m n) := by
  refine (div_le_div_of_nonneg_right (h _ (scale_mem n) _) (mass_pos hm n).le).trans ?_
  rw [mul_add,mul_one,add_div,mul_div_assoc]
  exact add_le_add (div_le_div_of_nonneg_left hD (floorMass_pos hm) (mass_ge hm n)) le_rfl

variable [IsFiniteMeasure μ] [IsFiniteMeasure τ]

theorem blurred_comparison (hm : 1 < m) (hD : 0 ≤ D)
    (h : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ c, probe μ δ c ≤ D * (1 + probe τ δ c))
    (hu : PeriodicTest u) (hn : ∀ y, 0 ≤ u y) (n : ℕ) :
    (∫ y, blur n u y ∂μ) ≤ D / floorMass m * (∫ y, u y ∂torusVolume m) +
      D * (∫ y, blur n u y ∂τ) := by
  obtain ⟨hi,he⟩ := probe_integral hu n μ
  obtain ⟨hj,hf⟩ := probe_integral hu n τ
  have ht := (hu.reflect (-offset m)).integrable
  have hb := integral_mono hi ((ht.const_mul (D / floorMass m)).add (hj.const_mul D))
  rw [← he,← hf,← integral_cell_sub hu.2 (-offset m),← integral_const_mul,← integral_const_mul D,
    ← integral_add' (ht.const_mul _) (hj.const_mul D)]
  apply hb
  intro c
  have ha := mul_le_mul_of_nonneg_left (normalized_comparison hm hD h n c)
    (hn (-offset m - c))
  simp only [Pi.add_apply]
  exact ha.trans_eq (by ring)

theorem test_comparison (hm : 1 < m) (hD : 0 ≤ D)
    (h : ∀ δ ∈ Ioc (0:ℝ) 1, ∀ c, probe μ δ c ≤ D * (1 + probe τ δ c))
    (hu : PeriodicTest u) (hn : ∀ y, 0 ≤ u y) :
    (∫ y, u y ∂μ) ≤ D / floorMass m * (∫ y, u y ∂torusVolume m) +
      D * (∫ y, u y ∂τ) :=
  le_of_tendsto_of_tendsto' (blur_integral hm hu μ)
    (tendsto_const_nhds.add ((blur_integral hm hu τ).const_mul D))
    (blurred_comparison hm hD h hu hn)

end Shear.Green

end

end JabinWang
