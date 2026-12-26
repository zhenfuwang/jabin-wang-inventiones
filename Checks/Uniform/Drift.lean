import Checks.Uniform.Partial
import JabinWang.KernelEquations
import JabinWang.DivergenceSize

/-!
# Drift of uniformly distributed particles

With zero interaction, the drift of each particle can be tested while
holding all other positions fixed. Its integral vanishes for every
smooth periodic configuration test if the external field is solenoidal.
-/

namespace JabinWang.Checks
open MeasureTheory Finset Filter
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {e : Fin d → E} {φ : (Fin N → Cell d) → ℝ}

private theorem uniform_external (hF : BoundedDivergence F 0 e)
    (hi : Integrable F (torusVolume d)) (hφ : JointPeriodicTest φ) (i : Fin N) :
    (∫ x, ∑ j, ⟪F (x i), e j⟫ * jointPartial i j φ x
      ∂Measure.pi fun _ => torusVolume d) = 0 := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  have hFi : Integrable (fun x => F (x i)) m :=
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).integrable_comp_of_integrable hi
  refine integral_zero_of_update i (integrable_finset_sum univ fun j _ => ?_) ?_
  · obtain ⟨B, hB⟩ := (partial_joint hφ i j).2.2
    have hb : MemLp (jointPartial i j φ) ⊤ m :=
      memLp_top_of_bound (partial_joint hφ i j).1.continuous.aestronglyMeasurable B
        (ae_of_all _ hB)
    exact (hFi.inner_const (𝕜 := ℝ) (e j)).mul_of_top_left hb
  · intro x
    have hh := (hF.divergence _ (joint_update hφ x i)).2
    simp [joint_update_partial hφ] at hh
    simpa only [Function.update_self] using hh

/-- A divergence-free external field has zero weak drift on a uniform
product law for every particle count. -/
theorem uniform_drift (hF : BoundedDivergence F 0 e) (hi : Integrable F (torusVolume d))
    (hφ : JointPeriodicTest φ) (s : ℝ) :
    kernelConfiguration (N := N) (fun _ _ => 1) e F 0 φ s = 0 := by
  unfold kernelConfiguration kernelParticleDrift
  refine sum_eq_zero fun i _ => ?_
  rw [integral_particleSlice measurable_const (fun _ => zero_le_one)]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : ℝ))
  · simpa only [one_mul, configurationTest, inner_sum, real_inner_smul_right,
      jointPartial, mul_comm] using uniform_external hF hi hφ i
  · refine sum_eq_zero fun j _ => ?_
    unfold particleAction
    simp only [pairRow, regularizedAction, Pi.zero_apply, mul_zero, integral_zero,
      sum_const_zero, zero_div]
    exact tendsto_const_nhds.limUnder_eq

end JabinWang.Checks
