import Checks.JointField

/-!
# External drift of a smooth moving law

An integrable external current and the configuration pairing follow
from the one-particle weak divergence tests. There is no interaction.
-/

namespace JabinWang.Checks.MovingDensity
open MeasureTheory Set Filter Finset
open scoped RealInnerProductSpace ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : ℝ → (Fin N → Cell d) → ℝ} {t : ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ} {φ : (Fin N → Cell d) → ℝ}

theorem time_cell_top {g : ℝ × (Fin N → Cell d) → ℝ} (hg : Continuous g) (s : ℝ) :
    MemLp g ∞ ((volume.restrict (Ioc 0 s)).prod (jointVolume N d)) := by
  simpa [particleLaw, jointVolume] using
    (continuous_particle_top (ρ := fun _ _ => 1) (t := s) hg)

theorem current (h : MovingDensity p t) (hF : BoundedDivergence F f e) :
    InteriorCurrent (law p t) F e t := by
  intro φ hφ η hη
  have hm := time_cell_top (h.continuous.mul (hη.smooth.continuous.comp continuous_fst)) t
  have hc := (joint_advection_integrable hF hφ).comp_snd (volume.restrict (Ioc 0 t))
  refine (hc.mul_of_top_left hm).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.mul_apply, jointAdvection, Function.comp_apply, Function.uncurry, configurationTest,
    inner_sum, real_inner_smul_right, jointPartial, mul_comm, mul_left_comm, mul_assoc]

theorem configuration (h : MovingDensity p t) (ht : 0 ≤ t) (hF : BoundedDivergence F f e)
    (hφ : JointPeriodicTest φ) (s : ℝ) :
    kernelConfiguration (law p t) e F 0 φ s =
      ∫ x, law p t s x * jointAdvection F e φ x ∂jointVolume N d := by
  have hp := h.density ht s
  have hi (i : Fin N) : Integrable (fun x => law p t s x *
      ∑ j, ⟪F (x i), e j⟫ * jointPartial i j φ x) (jointVolume N d) :=
    (joint_component hF hφ i).mul_of_top_right (joint_top hp.test)
  have he (x) : law p t s x * jointAdvection F e φ x =
      ∑ i, law p t s x * ∑ j, ⟪F (x i), e j⟫ * jointPartial i j φ x := mul_sum _ _ _
  simp only [kernelConfiguration, kernelParticleDrift, he]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_particleSlice hp.test.1.continuous.measurable (fun x => (hp.positive x).le)]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · simp only [configurationTest, inner_sum, real_inner_smul_right, jointPartial, mul_comm]
  · refine sum_eq_zero fun j _ => ?_
    unfold particleAction
    simp only [pairRow, regularizedAction, Pi.zero_apply, mul_zero, integral_zero,
      sum_const_zero, zero_div]
    exact tendsto_const_nhds.limUnder_eq

end JabinWang.Checks.MovingDensity
