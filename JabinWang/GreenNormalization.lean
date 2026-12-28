import JabinWang.GreenChargeScale

/-!
# Positive normalized kernels at scales tending to zero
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

theorem charge_mass (hm : 1 < m) (hr : 0 < r) (hr' : r < 1) :
    floorMass m ≤ ∫ y, charge (r^2) (poleOrder m) y ∂torusVolume m := by
  let S := closedBall (-offset m) (r/2)
  have ht := charge_test m (sq_pos_of_pos hr) (poleOrder m)
  have hh : S.indicator (fun _ => floorMass m) ≤
      fun y => r^m * charge (r^2) (poleOrder m) y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      exact charge_on_ball hm hr hy
    rw [indicator_of_notMem hy]
    exact mul_nonneg (by positivity) (charge_nonneg (sq_pos_of_pos hr) (pole_nonneg hm) _)
  have he := integral_mono ((integrable_const _).indicator measurableSet_closedBall)
    (ht.integrable.const_mul _) hh
  rw [integral_indicator_const _ measurableSet_closedBall,smul_eq_mul,inner_volume m hr hr',
    integral_const_mul] at he
  exact le_of_mul_le_mul_left he (by positivity)

def width (n : ℕ) := stepSize n / 2
def scale (n : ℕ) := width n ^ 2
def mass (m n : ℕ) := ∫ y, charge (scale n) (poleOrder m) y ∂torusVolume m
def kernel (n : ℕ) (y : Cell m) := charge (scale n) (poleOrder m) y / mass m n

theorem width_pos (n : ℕ) : 0 < width n := half_pos (stepSize_mem n).1

theorem width_lt (n : ℕ) : width n < 1 := by
  unfold width
  linarith only [(stepSize_mem n).2]

theorem scale_mem (n : ℕ) : scale n ∈ Ioc (0:ℝ) 1 :=
  ⟨sq_pos_of_pos (width_pos _),pow_le_one₀ (width_pos _).le (width_lt _).le⟩

theorem scale_limit : Tendsto scale atTop (𝓝 0) := by
  simpa only [scale,width,stepSize,zero_div,zero_pow (by decide : 2 ≠ 0)] using
    (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)).pow 2

theorem mass_ge (hm : 1 < m) (n : ℕ) : floorMass m ≤ mass m n :=
  charge_mass hm (width_pos n) (width_lt n)

theorem mass_pos (hm : 1 < m) (n : ℕ) : 0 < mass m n :=
  (floorMass_pos hm).trans_le (mass_ge hm n)

theorem kernel_nonneg (hm : 1 < m) (n : ℕ) (y : Cell m) : 0 ≤ kernel n y :=
  div_nonneg (charge_nonneg (scale_mem _).1 (pole_nonneg hm) _) (mass_pos hm n).le

theorem kernel_test (m n : ℕ) : PeriodicTest (kernel (m := m) n) :=
  ⟨(charge_test m (scale_mem n).1 _).1.div_const _,fun b x =>
    congrArg (· / mass m n) ((charge_test m (scale_mem n).1 _).2 b x)⟩

theorem kernel_mass (hm : 1 < m) (n : ℕ) :
    (∫ y, kernel n y ∂torusVolume m) = 1 := by
  unfold kernel
  rw [integral_div]
  exact div_self (mass_pos hm n).ne'

end Shear.Green

end

end JabinWang
