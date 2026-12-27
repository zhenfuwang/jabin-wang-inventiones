import JabinWang.LipschitzPartial
import JabinWang.HamiltonianKernel
import JabinWang.BoundedKernel

/-!
# The gradient case in Section 1.3

A bounded potential controls the first negative Sobolev norm. A
Lipschitz potential also controls the divergence. In the latter case
the gradient is a bounded periodic function and its action on every
test is exactly the distributional one.
-/

namespace JabinWang
open MeasureTheory Finset
open scoped ENNReal NNReal

variable {d : ℕ} {ψ : Cell d → ℝ} {C : ℝ≥0}

noncomputable def gradientDistribution (ψ : Cell d → ℝ) : KernelDistribution d :=
  fun i φ => -(∫ x, ψ x * cellPartial i φ x ∂torusVolume d)

theorem gradient_potential (ψ : Cell d → ℝ) :
    IsPotential (gradientDistribution ψ) (fun i j => if i = j then ψ else 0) := by
  intro i φ _
  rw [gradientDistribution, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem gradient_size (h : MemLp ψ ∞ (torusVolume d)) :
    PotentialSize (gradientDistribution ψ) (eLpNorm ψ ∞ (torusVolume d)).toReal := by
  refine (gradient_potential ψ).size_of_ae ENNReal.toReal_nonneg ?_ ?_
  · intro i j
    split
    · exact h.aemeasurable
    · exact aemeasurable_const
  · intro i j
    split
    · exact cell_linf_bound h
    · exact ae_of_all _ fun _ => by simp

noncomputable def gradientKernel (ψ : Cell d → ℝ) : KernelDistribution d :=
  functionKernel (fun i => cellPartial i ψ)

variable (h : LipschitzWith C ψ)
  (hp : ∀ b : Fin d → ℤ, Function.Periodic ψ (fun l => (b l : ℝ)))
include h hp

theorem gradient_action (i : Fin d) {φ : Cell d → ℝ} (hφ : PeriodicTest φ) :
    gradientKernel ψ i φ = gradientDistribution ψ i φ :=
  lipschitz_torus_partial h hp i φ hφ

theorem gradient_lipschitz_size : PotentialSize (gradientKernel ψ) C := by
  let V := fun i j : Fin d => if i = j then (fun x => ψ x - ψ 0) else (0 : Cell d → ℝ)
  have hv : IsPotential (gradientKernel ψ) V := by
    intro i φ hφ
    rw [gradient_action h hp i hφ, gradientDistribution, sum_eq_single i]
    · simp only [V, if_true, sub_mul]
      have hi : Integrable ψ (torusVolume d) := by
        have hc := h.continuous.locallyIntegrable (μ := volume) |>.integrableOn_isCompact (isCompact_Icc (a := (0 : Cell d)) (b := 1))
        exact hc.mono_set fun _ hx => ⟨fun j => (hx j trivial).1, fun j => (hx j trivial).2.le⟩
      rw [integral_sub ((hφ.partial i).integrable_mul_right hi)
        ((hφ.partial i).integrable.const_mul _), integral_const_mul, hφ.integral_partial, mul_zero, sub_zero]
    · intro j _ hj
      simp [V, Ne.symm hj]
    · simp
  refine hv.size_of_ae C.coe_nonneg ?_ ?_
  · intro i j
    unfold V
    split
    · exact (h.continuous.measurable.sub_const _).aemeasurable
    · exact aemeasurable_const
  · intro i j
    unfold V
    split
    · exact lipschitz_oscillation h
    · exact ae_of_all _ fun _ => by simp

theorem gradient_div_size : PotentialSize (kernelDiv (gradientKernel ψ)) C := by
  refine ⟨C.coe_nonneg, fun _ i => cellPartial i ψ, fun _ _ _ => rfl, fun _ i =>
    ⟨measurable_fderiv_apply_const ℝ ψ _, cellPartial_periodic hp i,
      ae_of_all _ (lipschitz_partial_bound h i)⟩⟩

theorem gradient_norm : kernelNorm (gradientKernel ψ) ≤ 2 * (C : ℝ) := by
  rw [kernelNorm, two_mul]
  exact add_le_add (gradient_lipschitz_size h hp).norm_le (gradient_div_size h hp).norm_le

theorem gradient_absolute (i : Fin d) : AbsolutePotential (cellPartial i ψ) :=
  absolutePotential_of_bounded (measurable_fderiv_apply_const ℝ ψ _) (cellPartial_periodic hp i)
    (lipschitz_partial_bound h i)

end JabinWang
