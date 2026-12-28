import JabinWang.SkewVariation

/-!
# An affine constraint for the additional distributional drift
-/

namespace JabinWang

open MeasureTheory Filter Existence Finset
open Set (Icc Ioo Ioc Ico)
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Skew

variable {N d : ℕ} {T s τ σ : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Potential d} {L : System d E} {P : Initial N d} {v : Population N d T}
    {φ ψ : SpaceTime N d → ℝ}

namespace Potential

variable (A : Potential d) (L : System d E) (P : Initial N d)

/-- The weak balance including the new current. -/
def residual (u : Test N d T) (v : Population N d T) :=
  L.residual P u v + ∫ z, A.variation u.val v z ∂region N d T

theorem residual_observable (u : Test N d T) : Observable (A.residual L P u) :=
  (L.residual_observable P u).add (A.variation_integrand u.moving T).observable

theorem residual_add (u w : Test N d T) (v : Population N d T) :
    A.residual L P (u.add w) v = A.residual L P u v + A.residual L P w v := by
  unfold residual
  rw [L.residual_add]
  simp only [Test.add, A.variation_add u.moving w.moving]
  rw [integral_add ((A.variation_integrand u.moving T).integrable v)
    ((A.variation_integrand w.moving T).integrable v)]
  ring

theorem residual_scale (u : Test N d T) (c : ℝ) (v : Population N d T) :
    A.residual L P (u.scale c) v = c * A.residual L P u v := by
  unfold residual
  rw [L.residual_scale]
  simp only [Test.scale, A.variation_scale u.moving, integral_const_mul, mul_add]

theorem residual_time {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (ht : r T = 0)
    (v : Population N d T) :
    A.residual L P (Test.time N d hr ht) v =
      r 0 + ∫ z, v.p z * deriv r z.1 ∂region N d T := by
  rw [residual, L.residual_time]
  simp only [Test.time, variation_time, integral_zero, add_zero]

theorem residual_mass (T c : ℝ) :
    ∃ u : Test N d T, ∀ v, A.residual L P u v =
      c * ((∫ z, v.p z ∂region N d T) - T) := by
  let r := fun s => c * (s - T)
  have h : ContDiff ℝ ∞ r := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have he : r T = 0 := by simp [r]
  have hd : deriv r = fun _ => c := by
    funext x
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const T).const_mul c).deriv
  refine ⟨Test.time N d h he, fun v => ?_⟩
  rw [A.residual_time, hd, integral_mul_const]
  dsimp [r]
  ring

theorem residual_relabel {e : Perm N} (hf : Fixed v e)
    (hp : ExchangeableDensity (torusVolume d) P.p) (u : Test N d T) :
    A.residual L P (u.relabel e) v = A.residual L P u v := by
  unfold residual
  rw [L.residual_relabel hf P hp]
  simp only [A.variation_relabel hf]
  exact congrArg (_ + ·) ((shuffle_preserves d T e).integral_comp' (A.variation u.val v))

theorem single (u : Test N d T) (h : TimeWeight T) (hT : 0 ≤ T) :
    A.residual L P u (u.witness h).toState +
      (L.production N T).penalty P.S h (u.witness h).toState ≤ 0 := by
  simp only [residual, A.variation_witness, integral_zero, add_zero]
  exact L.single P u h hT

end Potential

end Skew

end

end JabinWang
