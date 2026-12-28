import JabinWang.GreenPairKernel

/-!
# Uniform volume estimates for the potential and its charge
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

/-- A subcritical power controls both the logarithmic potential in
two dimensions and the Newtonian powers in higher dimensions. -/
theorem potential_mean_bound (hm : 1 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioc (0:ℝ) 1,
      (∫ y, potential δ (poleOrder m) y ∂torusVolume m) ≤ C := by
  let s := poleOrder m + 1/2
  have hm' : 0 < m := by omega
  have hs : 0 ≤ s := add_nonneg (pole_nonneg hm) (by norm_num)
  have hd : 2*s < m := by unfold s poleOrder; linarith
  obtain ⟨D,hD,h⟩ := LowerOrder.potential_le m
    (show poleOrder m < s by unfold s; linarith) 1 one_pos
  have hi := (integrable_const D).add (power_integrable hm' hd)
  refine ⟨_,integral_nonneg (μ := torusVolume m) (f := fun y : Cell m => D + power (2*s) y)
    (fun _ => add_nonneg hD (power_nonneg _ _)),fun δ hδ => ?_⟩
  refine integral_mono_ae (potential_test m hδ.1 _).integrable hi ?_
  filter_upwards [radius_regular hm'] with y hy
  have he := h δ hδ y
  rw [one_mul] at he
  exact he.trans (add_le_add le_rfl (barrier_le hδ.1.le hs hy.1 hy.2))

/-- Applying the transport inequality to stationary volume gives
a uniform upper bound on the mass, complementing the ball lower bound. -/
theorem mass_upper (hm : 1 < m) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, mass m n ≤ M := by
  obtain ⟨C,hC,hc⟩ := potential_mean_bound hm
  obtain ⟨D,hD,hd⟩ := charge_estimate hm one_pos zero_le_one zero_le_one
  have hi := intensity_pos (show (0:ℝ) < 1 by norm_num)
  refine ⟨(2*C + D + 1) / intensity 1,by positivity,fun n => ?_⟩
  have h := (hd _ _ (volume_transport m) _ (scale_mem n) 0).1
  simp only [probe,start,add_zero] at h
  rw [le_div_iff₀ hi,mul_comm,mass]
  linarith only [h,hc _ (scale_mem n)]

end Shear.Green

end

end JabinWang
