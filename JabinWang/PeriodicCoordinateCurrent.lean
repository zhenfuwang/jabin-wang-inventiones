import JabinWang.PeriodicCoordinateAnnihilation
import JabinWang.SolenoidalPerturbation

/-!
# Cancellation of the transverse current for nonuniform coordinate laws
-/

namespace JabinWang

open MeasureTheory Filter Set Existence
open scoped Topology ENNReal RealInnerProductSpace

variable {N d : ℕ} {φ ψ p q : Config N d → ℝ}
  {b : Axis N d → Config N d → ℝ} {σ r T t : ℝ} {ρ : ℝ → Config N d → ℝ}

namespace PeriodicFlow

variable {k g : Config N d → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {w : Fin N → SpaceTime N d → E} {e : Fin d → E} {a : Axis N d}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}

variable {K H : Fin d → Cell d → ℝ} {τ : KernelDistribution d}
  {u : Cell d → ℝ} {i l : Fin N} {j : Fin d}

variable {μ ν : ℝ → Config N d → ℝ} {v : Fin N → SpaceTime N d → E}
  {G : Cell d → E} {f' : Cell d → ℝ} {θ : ℝ}

variable {A : (Config N d → ℝ) → Prop} {ξ : ℝ → Config N d → ℝ}


variable {m : ℕ} {c : Fin m ↪ Fin d}

/-- The drift of a joint test due to one label. -/
noncomputable def fieldAction (e : Fin d → E) (F : Cell d → E) (i : Fin N)
    (φ : Config N d → ℝ) (x : Config N d) :=
  ∑ j, fieldComponent F e j (x i) * jointPartial i j φ x

theorem fieldAction_integrable (hF : BoundedDivergence F f e)
    (hf : JointPeriodicTest φ) (i : Fin N) : Integrable (fieldAction e F i φ) (base N d) := by
  apply integrable_finset_sum
  intro j _
  exact (partial_joint hf i j).weighted
    ((measurePreserving_eval (fun _ : Fin N => torusVolume d) i).integrable_comp_of_integrable
      (hF.component_integrable j))

theorem fieldAction_zero (hF : BoundedDivergence F 0 e)
    (hf : JointPeriodicTest φ) (i : Fin N) :
    (∫ x, fieldAction e F i φ x ∂base N d) = 0 := by
  refine Eq.trans (integral_eq_of_update (torusVolume d) i (fieldAction_integrable hF hf i)
    (integrable_const (0:ℝ)) (fun x => ?_)) (by simp)
  simpa only [Pi.zero_apply,zero_mul,integral_zero,zero_eq_neg,fieldAction,fieldComponent,
    Function.update_self,joint_update_partial hf] using (hF.divergence _ (joint_update hf x i)).2

theorem fieldAction_mul (hf : JointPeriodicTest φ) (hg : JointPeriodicTest ψ)
    (e : Fin d → E) (F : Cell d → E) (i : Fin N) (x : Config N d) :
    fieldAction e F i (fun y => φ y * ψ y) x =
      fieldAction e F i φ x * ψ x + fieldAction e F i ψ x * φ x := by
  unfold fieldAction
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [jointPartial,fderiv_fun_mul (hf.1.differentiable (by simp) x)
    (hg.1.differentiable (by simp) x),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem Retained.fieldAction (hr : Retained c ψ) (hg : JointPeriodicTest ψ)
    (hF : ∀ j, fieldComponent F e (c j) =ᵐ[torusVolume d] 0) (i : Fin N) :
    ∀ᵐ x ∂base N d, fieldAction e F i ψ x = 0 := by
  have he := ae_all_iff.mpr fun j =>
    (measurePreserving_eval (fun _ : Fin N => torusVolume d) i).quasiMeasurePreserving.ae (hF j)
  filter_upwards [he] with x hx
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ∈ range c
  · obtain ⟨l,rfl⟩ := hj
    exact mul_eq_zero_of_left (hx l) _
  · exact mul_eq_zero_of_right _ (hr.zero hg hj i x)

/-- Only integrability of the actual action under the particle density
is needed. No integrability exponent larger than one occurs here. -/
theorem UniformComplement.current (h : UniformComplement c p)
    (hF : BoundedDivergence F 0 e) (hz : ∀ j, fieldComponent F e (c j) =ᵐ[torusVolume d] 0)
    (hf : JointPeriodicTest φ) (i : Fin N)
    (hi : Integrable (fun x => p x * fieldAction e F i φ x) (base N d)) :
    (∫ x, p x * fieldAction e F i φ x ∂base N d) = 0 := by
  apply h.pair_zero_of_integrable (fieldAction_integrable hF hf i) hi
  intro ψ hg hr
  refine Eq.trans (integral_congr_ae ?_) (fieldAction_zero hF (hf.mul hg) i)
  filter_upwards [hr.fieldAction hg hz i] with x hx
  simp only [fieldAction_mul hf hg,hx,zero_mul,add_zero]

end PeriodicFlow

end JabinWang
