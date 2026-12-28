import JabinWang.ShearTiltedChaos
import Checks.ShearGeneral

/-!
# Growing marginals for a compressible shear at unbounded viscosities
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section

theorem sqrt_sublinear :
    Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ) / N) atTop (𝓝 0) := by
  have ht := tendsto_one_div_atTop_nhds_zero_nat.sqrt
  rw [Real.sqrt_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => by positivity) ?_
  intro N
  have hh : (Nat.sqrt N : ℝ) ≤ Real.sqrt N :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (Nat.le_sqrt'.mp (le_refl (Nat.sqrt N))))
  refine (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)).trans_eq ?_
  dsimp only
  rw [Real.sqrt_div_self,Real.sqrt_div zero_le_one,Real.sqrt_one,one_div]

theorem sqrt_grows : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [eventually_ge_atTop (j*j)] with _ hn using Nat.le_sqrt.mpr hn

/-- Even the unbounded choice of particle viscosity N allows uniform
chaos for a growing number of coordinates. -/
theorem growing_example {T : ℝ} (hT : 0 < T) :
    ∃ ρ w, Family (fun N => tilted N 3 2) ρ w basis (profile 1 (5/2)) interaction T
        (fun N => (N:ℝ)) ∧
      Tendsto (fun N => intervalKL (ρ N) (fun _ _ => 1) T) atTop (𝓝 0) ∧
      Tendsto (fun N => intervalMarginalError (Nat.sqrt N) (ρ N) (fun _ _ => 1) T)
        atTop (𝓝 0) := by
  obtain ⟨hk,hd,hp⟩ := admissible_kernel
  have hτ (N : ℕ) (hN : 0 < N) : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  obtain ⟨ρ,w,h,he,hm⟩ := tilted_chaos (by decide : 2 < 3)
    (by norm_num : 0 ≤ (2:ℝ)) (by norm_num) (by norm_num : 0 ≤ (5:ℝ)/2)
    (by norm_num) one_pos (by norm_num) hT one_pos (τ := fun N => (N:ℝ)) hτ basis hk hd hp
  exact ⟨ρ,w,h,he,hm Nat.sqrt (sqrt_grows.eventually (eventually_gt_atTop 0)) sqrt_sublinear⟩

end

end Checks.ShearBoundary

end JabinWang
