import Checks.MovingDensity
import Checks.Uniform.Drift

/-!
# Testing the weak divergence on configuration space

Freeze all but one coordinate, use the one-particle divergence
identity, then integrate the frozen coordinates. The external current
is integrable on smooth bounded densities even for an unbounded field.
-/

namespace JabinWang.Checks
open MeasureTheory Set Finset Filter
open scoped RealInnerProductSpace ENNReal

noncomputable abbrev jointVolume (N d : ℕ) :=
  Measure.pi (fun _ : Fin N => torusVolume d)

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}
  {p φ : (Fin N → Cell d) → ℝ}

noncomputable def jointAdvection (F : Cell d → E) (e : Fin d → E)
    (φ : (Fin N → Cell d) → ℝ) (x : Fin N → Cell d) : ℝ :=
  ∑ i, ∑ j, ⟪F (x i), e j⟫ * jointPartial i j φ x

noncomputable def jointDiv (f : Cell d → ℝ) (x : Fin N → Cell d) := ∑ i, f (x i)

theorem joint_top (hφ : JointPeriodicTest φ) : MemLp φ ∞ (jointVolume N d) := by
  obtain ⟨C, hC⟩ := hφ.2.2
  exact memLp_top_of_bound hφ.1.continuous.aestronglyMeasurable C (ae_of_all _ hC)

theorem joint_component (hF : BoundedDivergence F f e) (hφ : JointPeriodicTest φ) (i : Fin N) :
    Integrable (fun x => ∑ j, ⟪F (x i), e j⟫ * jointPartial i j φ x) (jointVolume N d) := by
  refine integrable_finset_sum _ fun j _ => ?_
  have hi : Integrable (fun x => ⟪F x, e j⟫) (torusVolume d) :=
    hF.distributional.tests.integrable_inner measurable_id j
  have hh := (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).integrable_comp_of_integrable hi
  exact hh.mul_of_top_left (joint_top (partial_joint hφ i j))

theorem joint_advection_integrable (hF : BoundedDivergence F f e) (hφ : JointPeriodicTest φ) :
    Integrable (jointAdvection F e φ) (jointVolume N d) :=
  integrable_finset_sum _ fun i _ => joint_component hF hφ i

theorem joint_div_integrable (hF : BoundedDivergence F f e) (N : ℕ) :
    Integrable (jointDiv (N := N) f) (jointVolume N d) :=
  integrable_finset_sum _ fun i _ =>
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).integrable_comp_of_integrable
      (hF.div_mem.integrable le_top)

theorem joint_field_parts (hF : BoundedDivergence F f e) (hφ : JointPeriodicTest φ) :
    (∫ x, jointAdvection F e φ x ∂jointVolume N d) =
      -(∫ x, jointDiv f x * φ x ∂jointVolume N d) := by
  have hi (i : Fin N) : Integrable (fun x => f (x i) * φ x) (jointVolume N d) :=
    ((measurePreserving_eval (fun _ : Fin N => torusVolume d) i).integrable_comp_of_integrable
      (hF.div_mem.integrable le_top)).mul_of_top_left (joint_top hφ)
  simp only [jointAdvection, jointDiv, sum_mul]
  rw [integral_finset_sum _ (fun i _ => joint_component hF hφ i),
    integral_finset_sum _ (fun i _ => hi i), ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => eq_neg_of_add_eq_zero_left ?_
  rw [← integral_add (joint_component hF hφ i) (hi i)]
  refine integral_zero_of_update i ((joint_component hF hφ i).add (hi i)) fun x => ?_
  obtain ⟨hint, he⟩ := hF.divergence _ (joint_update hφ x i)
  have hfi : Integrable (fun y => f y * φ (Function.update x i y)) (torusVolume d) :=
    (hF.div_mem.integrable le_top).mul_of_top_left
      (joint_update hφ x i).memLp_top_cell
  simp only [joint_update_partial hφ] at hint he
  simp only [Function.update_self]
  rw [integral_add hint hfi, he, add_neg_cancel]

theorem joint_advection_mul (F : Cell d → E) (e : Fin d → E)
    (hp : JointPeriodicTest p) (hφ : JointPeriodicTest φ) (x : Fin N → Cell d) :
    jointAdvection F e (fun y => p y * φ y) x =
      p x * jointAdvection F e φ x + jointAdvection F e p x * φ x := by
  simp only [jointAdvection, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [jointPartial, fderiv_fun_mul (hp.1.differentiable (by simp) x)
    (hφ.1.differentiable (by simp) x), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem joint_field_weighted (hF : BoundedDivergence F f e)
    (hp : JointPeriodicTest p) (hφ : JointPeriodicTest φ) :
    (∫ x, p x * jointAdvection F e φ x ∂jointVolume N d) =
      -(∫ x, (jointAdvection F e p x + jointDiv f x * p x) * φ x ∂jointVolume N d) := by
  have h := joint_field_parts hF (joint_product hp hφ)
  have ha : Integrable (fun x => jointAdvection F e p x * φ x) (jointVolume N d) :=
    (joint_advection_integrable hF hp).mul_of_top_left (joint_top hφ)
  have hb : Integrable (fun x => p x * jointAdvection F e φ x) (jointVolume N d) :=
    (joint_advection_integrable hF hφ).mul_of_top_right (joint_top hp)
  have hc : Integrable (fun x => jointDiv f x * (p x * φ x)) (jointVolume N d) :=
    (joint_div_integrable hF N).mul_of_top_left (joint_top (joint_product hp hφ))
  simp_rw [joint_advection_mul _ _ hp hφ] at h
  rw [integral_add hb ha] at h
  simp only [add_mul, mul_assoc]
  rw [integral_add ha hc]
  linarith

end JabinWang.Checks
