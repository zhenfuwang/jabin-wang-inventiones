import JabinWang.ExistenceConfiguration
import JabinWang.ExistenceIntegrand
import JabinWang.ExistenceProblem

/-!
# Weak spatial differentiation as a closed constraint
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

theorem spatial_top {φ : Config N d → ℝ} (h : JointPeriodicTest φ) :
    MemLp φ ∞ (base N d) := by
  obtain ⟨C,hC⟩ := h.2.2
  exact memLp_top_of_bound h.1.continuous.aestronglyMeasurable C
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC x))

theorem spatial_integrable {φ : Config N d → ℝ} (h : JointPeriodicTest φ) :
    Integrable φ (base N d) := (spatial_top h).integrable (by simp)

theorem spatial_partial_zero {φ : Config N d → ℝ} (h : JointPeriodicTest φ)
    (i : Fin N) (j : Fin d) : (∫ x, jointPartial i j φ x ∂base N d) = 0 := by
  have he := integral_eq_of_update (torusVolume d) i (spatial_integrable (partial_joint h i j))
    (g := fun _ => 0) (integrable_const _) (fun x => by
      simp only [integral_zero]
      simp_rw [← joint_update_partial h]
      exact (joint_update h x i).integral_partial j)
  simpa using he

theorem spatial_parts {p φ : Config N d → ℝ} (hp : JointPeriodicTest p)
    (h : JointPeriodicTest φ) (i : Fin N) (j : Fin d) :
    (∫ x, p x * jointPartial i j φ x + jointPartial i j p x * φ x ∂base N d) = 0 := by
  have hk : JointPeriodicTest (fun x => p x * φ x) :=
    joint_of_periodic (hp.1.mul h.1) fun a x =>
      congrArg₂ (· * ·) (hp.2.1 a x) (h.2.1 a x)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (spatial_partial_zero hk i j)
  unfold jointPartial
  erw [fderiv_mul (hp.1.differentiable (by simp) x) (h.1.differentiable (by simp) x)]
  simp [mul_comm]

noncomputable def pairing (i : Fin N) (j : Fin d) (φ : SpaceTime N d → ℝ)
    (v : Population N d T) (z : SpaceTime N d) :=
  v.p z * dx i j φ z + v.w (i,j) z * φ z

theorem pairing_integrand (T : ℝ) (i : Fin N) (j : Fin d) {φ : SpaceTime N d → ℝ}
    (h : MovingConfiguration φ) : Integrand (pairing (T := T) i j φ) :=
  (Integrand.density.mul (moving_top T (dx_moving h i j))).add
    ((Integrand.current (i,j)).mul (moving_top T h))

def Gradient (v : Population N d T) : Prop :=
  ∀ (i : Fin N) (j : Fin d) (φ : SpaceTime N d → ℝ), MovingConfiguration φ →
    (∫ z, pairing i j φ v z ∂region N d T) = 0

theorem Domain.imp {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Q : Prop}
    {F : State μ J → Prop} (h : Q → Domain F) : Domain (fun v => Q → F v) := by
  constructor
  · intro u v hu hv a b ha hb he hq
    exact (h hq).mix u v (hu hq) (hv hq) ha hb he
  intro l hl q hc he hq
  exact (h hq).closed hc (he.mono fun _ hx => hx hq)

theorem gradient_domain (N d : ℕ) (T : ℝ) : Domain (Gradient (N := N) (d := d) (T := T)) :=
  Domain.all fun i => Domain.all fun j => Domain.all fun _ => Domain.imp fun h =>
    (pairing_integrand T i j h).observable.zero

theorem gradient_smooth (v : Population N d T)
    (hp : ∀ t, JointPeriodicTest (fun x => v.p (t,x)))
    (hw : ∀ i j, v.w (i,j) = dx i j v.p) : Gradient v := by
  intro i j φ h
  rw [integral_prod _ ((pairing_integrand T i j h).integrable v)]
  have he (s : ℝ) : (∫ x, pairing i j φ v (s,x) ∂base N d) = 0 := by
    unfold pairing
    rw [hw]
    exact spatial_parts (hp s) (h.slice s) i j
  simp only [he, integral_zero]

end JabinWang.Existence
