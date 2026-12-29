import JabinWang.JFA.FinitePeriods
import JabinWang.JFA.VelocityGenerator

/-!
# Finite periodization commutes with the kinetic operator

The velocity Laplacian commutes by differentiating each translate
twice. Periodicity of the mean drift suffices for the first-order
part, since it acts as a coefficient.
-/

namespace JabinWang.JFA.TorusCell
open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace ENNReal Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C : TorusCell V} {R τ T M : ℝ} {A : Finset V} {ψ : Point V → ℝ}
    {d : ℕ} {e : OrthonormalBasis (Fin d) ℝ V}

theorem periodize_differential (A : Finset V) (hd : ContDiff ℝ ∞ ψ)
    (w v : Point V) : fderiv ℝ (periodize A ψ) w v =
      periodize A (fun x => fderiv ℝ ψ x v) w := by
  have hi (a : V) : DifferentiableAt ℝ (fun x => ψ (x + (0,-a,0))) w :=
    (hd.differentiable (by simp) _).comp w (differentiableAt_id.add_const _)
  unfold periodize
  rw [fderiv_fun_sum (u := A) (A := fun a x => ψ (x+(0,-a,0))) (fun a _ => hi a),
    ContinuousLinearMap.sum_apply]
  simp only [fderiv_comp_add_right]

theorem periodize_velocity (A : Finset V) (hd : ContDiff ℝ ∞ ψ) (i : Unit) (a : V) :
    velocityTest (single V) i a (periodize A ψ) =
      periodize A (velocityTest (single V) i a ψ) :=
  funext fun w => periodize_differential A hd w _

theorem periodize_laplacian (A : Finset V) (hd : ContDiff ℝ ∞ ψ)
    (e : OrthonormalBasis (Fin d) ℝ V) (w : Point V) :
    laplacianTest (single V) e (periodize A ψ) w =
      periodize A (laplacianTest (single V) e ψ) w := by
  unfold laplacianTest
  simp_rw [periodize_velocity A hd,fun i j =>
    periodize_velocity A (velocityTest_smooth (single V) i (e j) hd)]
  unfold periodize
  rw [Finset.sum_comm (s := A)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Periods.operator (u : Periods C R A) {b : ℝ → Phase V → V}
    (hb : C.Periodic (Function.uncurry b)) (hd : ContDiff ℝ ∞ ψ)
    (e : OrthonormalBasis (Fin d) ℝ V) (τ : ℝ) (w : Point V) :
    kineticOp (single V) e (singleScore b) τ (periodize A ψ) w =
      periodize A (kineticOp (single V) e (singleScore b) τ ψ) w := by
  rw [kineticOp,periodize_laplacian A hd,periodize_differential A hd]
  simp only [periodize,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : b w.1 (w.2 + (-a,0)) = b w.1 w.2 := by
    simpa only [Function.uncurry_apply_pair,Prod.mk_add_mk,add_zero] using
      hb (-a) (C.lattice.neg_mem (u.lattice a ha)) (w.1,w.2)
  simp [kineticOp,single,singleScore,he]

theorem operator_support (e : OrthonormalBasis (Fin d) ℝ V) (τ : ℝ)
    (b : ℝ → Phase V → V) {w : Point V}
    (hw : kineticOp (single V) e (singleScore b) τ ψ w ≠ 0) : w ∈ tsupport ψ := by
  by_contra hx
  apply hw
  have hz (i : Unit) (j : Fin d) :
      velocityTest (single V) i (e j) (velocityTest (single V) i (e j) ψ) w = 0 := by
    have hu : tsupport (velocityTest (single V) i (e j) ψ) ⊆ tsupport ψ := by
      apply closure_minimal _ isClosed_closure
      intro x h
      by_contra he
      apply h
      rw [velocityTest,fderiv_of_notMem_tsupport ℝ he]
      rfl
    rw [velocityTest,fderiv_of_notMem_tsupport ℝ (fun h => hx (hu h))]
    rfl
  rw [kineticOp,fderiv_of_notMem_tsupport ℝ hx]
  simp only [laplacianTest,hz,Finset.sum_const_zero,mul_zero,add_zero]
  rfl


end
end JabinWang.JFA.TorusCell
