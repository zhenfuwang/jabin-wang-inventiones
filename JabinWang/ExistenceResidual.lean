import JabinWang.ExistenceInitial
import JabinWang.ExistenceLinearity

/-!
# The affine weak balance and the mass test
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  (P : Initial N d)

noncomputable def residual (u : Test N d T) (v : Population N d T) :=
  (∫ x, P.p x * u.val (0,x) ∂base N d) + ∫ z, L.generator u.val v z ∂region N d T

theorem residual_observable (u : Test N d T) : Observable (L.residual P u) :=
  (Observable.const _).add (L.generator_integrand u.moving T).observable

theorem residual_add (u w : Test N d T) (v : Population N d T) :
    L.residual P (u.add w) v = L.residual P u v + L.residual P w v := by
  have hi (q : Test N d T) : Integrable (fun x => P.p x * q.val (0,x)) (base N d) :=
    P.integrable.mul_of_top_left (spatial_top (q.moving.slice 0))
  unfold residual
  simp only [L.generator_add]
  rw [integral_add ((L.generator_integrand u.moving T).integrable v)
    ((L.generator_integrand w.moving T).integrable v)]
  simp only [Test.add, mul_add]
  rw [integral_add (hi u) (hi w)]
  ring

theorem residual_scale (u : Test N d T) (c : ℝ) (v : Population N d T) :
    L.residual P (u.scale c) v = c * L.residual P u v := by
  unfold residual
  simp only [L.generator_scale]
  simp only [Test.scale, mul_left_comm (P.p _) c, integral_const_mul, mul_add]

theorem residual_time {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (ht : r T = 0)
    (v : Population N d T) :
    L.residual P (Test.time N d hr ht) v =
      r 0 + ∫ z, v.p z * deriv r z.1 ∂region N d T := by
  simp only [residual, Test.time, L.generator_time, integral_mul_const, P.mass, one_mul]

theorem residual_mass (T c : ℝ) :
    ∃ u : Test N d T, ∀ v, L.residual P u v = c * ((∫ z, v.p z ∂region N d T) - T) := by
  let r := fun s => c * (s - T)
  have h : ContDiff ℝ ∞ r := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have he : r T = 0 := by simp [r]
  have hd : deriv r = fun _ => c := by
    funext x
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const T).const_mul c).deriv
  refine ⟨Test.time N d h he, fun v => ?_⟩
  rw [L.residual_time, hd, integral_mul_const]
  dsimp [r]
  ring

end System

end JabinWang.Existence
