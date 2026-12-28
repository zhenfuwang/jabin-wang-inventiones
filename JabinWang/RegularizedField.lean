import JabinWang.SolenoidalSmoothing
import JabinWang.UniformCoordinates

/-!
# Smoothing a field with bounded distributional divergence
-/

namespace JabinWang

open MeasureTheory Set Existence Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {N d : ℕ} {κ τ : KernelDistribution d} {ρ : ℝ → Config N d → ℝ}
  {p : Config N d → ℝ} {T s σ : ℝ} {φ : SpaceTime N d → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {f : Cell d → ℝ} {e : Fin d → E} {w : Fin N → SpaceTime N d → E}

/-- Scalar velocity coefficients on the covering space. -/
noncomputable def fieldComponent (F : Cell d → E) (e : Fin d → E) (j : Fin d) (x : Cell d) :=
  ⟪F x, e j⟫

noncomputable def regularizedField (F : Cell d → E) (e : Fin d → E) (n : ℕ) (j : Fin d) :=
  smoothSeq volume (fieldComponent F e j) n

namespace BoundedDivergence

variable (h : BoundedDivergence F f e)
include h

theorem component_integrable (j : Fin d) : Integrable (fieldComponent F e j) (torusVolume d) :=
  h.distributional.tests.integrable_inner measurable_id j

theorem component_periodic (j : Fin d) (a : Fin d → ℤ) :
    Function.Periodic (fieldComponent F e j) (fun l => (a l : ℝ)) :=
  fun x => congrArg (fun v => ⟪v,e j⟫) (h.periodic a x)

theorem component_local (j : Fin d) : LocallyIntegrable (fieldComponent F e j) volume :=
  periodic_locallyIntegrable (h.component_periodic j) (h.component_integrable j)

theorem regularized_test (n : ℕ) (j : Fin d) : PeriodicTest (regularizedField F e n j) :=
  ⟨smoothSeq_smooth (h.component_local j) n, fun a => smoothSeq_periodic (h.component_periodic j a) n⟩

theorem regularized_approximation (j : Fin d) :
    LpApproximation (torusVolume d) 1 (fun n => regularizedField F e n j) (fieldComponent F e j) :=
  smoothSeq_torus_L1 (h.component_local j)

/-- The distributional identity commutes with mollification even
when the field is not square integrable. -/
theorem regularized_divergence (n : ℕ) :
    classicalDivergence (regularizedField F e n) = smoothSeq volume f n := by
  let D := classicalDivergence (regularizedField F e n)
  let u := smoothSeq volume f n
  have hi := h.div_mem.integrable le_top
  have hd : PeriodicTest D := classicalDivergence_test (h.regularized_test n)
  have hu : PeriodicTest u :=
    ⟨smoothSeq_smooth (periodic_locallyIntegrable h.div_periodic hi) n,
      fun a => smoothSeq_periodic (h.div_periodic a) n⟩
  have he (ψ) (hg : PeriodicTest ψ) :
      (∫ x, D x * ψ x ∂torusVolume d) = ∫ x, u x * ψ x ∂torusVolume d := by
    rw [← (integrableKernel_of_smooth (h.regularized_test n)).divergence.action ψ hg]
    have ha := smoothSeq_torus_swap hg.integrable hg.2 hi h.div_periodic n
    simp only [mul_comm (ψ _)] at ha
    rw [show (∫ x, u x * ψ x ∂torusVolume d) = _ from ha,
      h.distributional.externalField.divergence _ (hg.w11.test n)]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
    rw [hg.w11.test_grad]
    refine Eq.trans ?_ (smoothSeq_torus_swap (hg.partial j).integrable (hg.partial j).2
      (h.component_integrable j) (h.component_periodic j) n)
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have hv : PeriodicTest (fun x => D x - u x) :=
    ⟨hd.1.sub hu.1, fun a => (hd.2 a).sub (hu.2 a)⟩
  funext x
  apply sub_eq_zero.mp
  refine hv.zero_of_square ?_ x
  simp only [sub_mul]
  rw [integral_sub (hv.integrable_mul_right hd.integrable) (hv.integrable_mul_right hu.integrable),
    he _ hv,sub_self]

end BoundedDivergence

end JabinWang
