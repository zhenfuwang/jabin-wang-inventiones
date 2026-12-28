import JabinWang.ShearJointFailure
import Checks.ShearGeneral

/-!
# Joint entropy on both sides of the shear threshold
-/

namespace JabinWang

namespace Checks.ShearBoundary

open MeasureTheory Filter Set Shear Waves
open scoped ENNReal Topology

noncomputable section


def vanishing (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

theorem vanishing_limit : Tendsto vanishing atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem vanishing_pos (N : ℕ) : 0 < vanishing N := by unfold vanishing; positivity

/-- Keep the same drift, interaction and viscosities in both examples.
Both sequences have infinite initial speed at each positive particle count. -/
theorem joint_threshold {κ : KernelDistribution 4} {T : ℝ} (hT : 0 < T)
    (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ) (hp : Parallel (m := 3) κ) :
    Tendsto vanishing atTop (𝓝 0) ∧
    (∃ ρ w, Family (fun N => tilted N 3 2) ρ w basis (profile 1 (5/2)) κ T vanishing ∧
      JointEntropyConvergence ρ w vanishing T ∧
      Tendsto (fun N => intervalMarginalError N (ρ N) (fun _ _ => 1) T) atTop (𝓝 0)) ∧
    Tendsto (fun N => absoluteKL (base N 3) (tilted N 3 (5/2))) atTop (𝓝 0) ∧
    Tendsto (fun N => eLpNorm (tilted N 3 (5/2) - fun _ => (1 : ℝ)) 1 (base N 3))
      atTop (𝓝 0) ∧
    ∀ N, 0 < N → NoFlow (m := 3) basis drift κ (tilted N 3 (5/2)) ∧
      ∀ i : Fin N, ∀ b ∈ ({2,5/2} : Set ℝ), ¬ Integrable (fun x => ‖drift (x i)‖)
        (lawOfDensity (base N 3) (tilted N 3 b)) := by
  have hm : 2 < 3 := by decide
  have hb : 0 ≤ (5:ℝ)/2 := by norm_num
  have hb' : (5:ℝ)/2 < (↑(3:ℕ) : ℝ) := by norm_num
  obtain ⟨ρ,w,h,hc⟩ := tilted_joint hm (by norm_num : 0 ≤ (2:ℝ)) (by norm_num)
    hb hb' one_pos (by norm_num) hT (fun N _ => vanishing_pos N) basis hk hd hp
  refine ⟨vanishing_limit, ⟨ρ,w,h,hc,hc.marginal id⟩, tilted_total (by decide) hb hb',
    tilted_distance (by decide) hb hb',fun N hN => ⟨?_,fun i b hb => ?_⟩⟩
  · exact tilted_no_flow hN hm hb hb' hb hb' one_pos (by norm_num) basis hp
  · rcases hb with (rfl | hb)
    · exact (modulated_data hN (by norm_num) (by norm_num)).2.2.2 i
    · have : b = 5/2 := hb
      subst b
      exact (modulated_data hN (by norm_num) (by norm_num)).2.2.2 i

end

end Checks.ShearBoundary

end JabinWang
