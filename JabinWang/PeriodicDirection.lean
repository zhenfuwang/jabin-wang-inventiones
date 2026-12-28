import JabinWang.PeriodicInvariance

/-!
# Vanishing weak derivatives along independent translation symmetries
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ContDiff ENNReal

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

/-- A zero weak partial derivative of a configuration density.
The density only enters through its action on smooth periodic tests. -/
def FlatDirection (p : Config N d → ℝ) (i : Fin N) (j : Fin d) : Prop :=
  ∀ φ, JointPeriodicTest φ → (∫ x, p x * jointPartial i j φ x ∂base N d) = 0

variable {i : Fin N} {j : Fin d}

theorem FlatDirection.weighted (hp : FlatDirection p i j) (hf : JointPeriodicTest φ)
    (hg : JointPeriodicTest ψ) (hz : ∀ x, jointPartial i j ψ x = 0) :
    (∫ x, p x * (jointPartial i j φ x * ψ x) ∂base N d) = 0 := by
  have he (x) : jointPartial i j (fun y => φ y * ψ y) x = jointPartial i j φ x * ψ x := by
    have hx : fderiv ℝ ψ x (Pi.single i (Pi.single j 1)) = 0 := hz x
    simp only [jointPartial, fderiv_fun_mul (hf.1.differentiable (by simp) x)
      (hg.1.differentiable (by simp) x), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hx, mul_zero, zero_add, mul_comm]
  simpa only [he] using hp _ (hf.mul hg)

/-- A symmetry of the drift forces the corresponding partial derivative
of an initially uniform density to vanish, up to the terminal trace. -/
theorem Equation.flat (h : Equation ρ b σ T) (hσ : 0 < σ) (hr : 0 ≤ r)
    (hd : ∀ x, -r ≤ divergence b x) (h₀ : ρ 0 =ᵐ[base N d] fun _ => 1)
    (hz : ∀ s : ℝ, ∀ a, Function.Periodic (b a) (s • (Pi.single i (Pi.single j 1) : Config N d)))
    (ht : t ∈ Icc 0 T) : FlatDirection (ρ t) i j := by
  intro φ hf
  let v : Config N d := Pi.single i (Pi.single j 1)
  let g := convolve (fun x => φ (0-x)) (ρ t)
  have hg := convolve_test (hf.reflect 0) (h.integrable ht)
  have hc : (fun s : ℝ => g (s • v)) = fun _ => ∫ x, ρ t x * φ x ∂base N d := by
    funext s
    simpa only [g,convolve,v,zero_sub,neg_sub] using h.invariant hσ hr hd h₀ (hz s) ht hf
  have hv : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hu : HasDerivAt (fun s : ℝ => g (s • v)) (grad (i,j) g 0) 0 := by
    simpa only [Function.comp_def,zero_smul] using
      (hg.1.differentiable (by simp) ((0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hv
  rw [hc] at hu
  have he := hu.unique (hasDerivAt_const _ _)
  unfold g at he
  rw [grad_convolve (hf.reflect 0) (h.integrable ht), grad_reflect hf] at he
  simp only [convolve, zero_sub, neg_neg, mul_neg, integral_neg, neg_eq_zero] at he
  exact he

end PeriodicFlow

end JabinWang
