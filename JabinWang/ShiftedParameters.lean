import JabinWang.ShiftedInverse

/-!
# Continuous dependence of the implicit trial and its time derivative
-/

namespace JabinWang
namespace Existence

open MeasureTheory Real Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

variable {R p q w r t a b C : ℝ}

namespace ShiftMix

variable (M : ShiftMix)

/-- Strict order comparisons at fixed logarithmic densities suffice for
continuity, including simultaneous variation of all three parameters. -/
theorem inverse_continuous {X : Type*} [TopologicalSpace X] {A B u : X → ℝ}
    (ha : ∀ x, 0 < A x) (hb : ∀ x, 0 ≤ B x)
    (hA : Continuous A) (hB : Continuous B) (hu : Continuous u) :
    Continuous (fun x => M.inverse (A x) (B x) (u x)) := by
  have hf (y : ℝ) : Continuous (fun x => M.transform (A x) (B x) y) :=
    (hA.mul continuous_const).add (hB.mul continuous_const)
  have he (x) := M.right_inv (ha x) (hb x) (u x)
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · have hl := ((M.strict (ha x) (hb x)) hy).trans_eq (he x)
    filter_upwards [(hf y).continuousAt.eventually_lt hu.continuousAt hl] with z hz
    exact (M.strict (ha z) (hb z)).lt_iff_lt.mp (hz.trans_eq (he z).symm)
  have hl := (he x).symm.trans_lt ((M.strict (ha x) (hb x)) hy)
  filter_upwards [hu.continuousAt.eventually_lt (hf y).continuousAt hl] with z hz
  exact (M.strict (ha z) (hb z)).lt_iff_lt.mp ((he z).trans_lt hz)

private theorem difference_mul {f g : ℝ → ℝ} (hf : HasDerivAt f r t)
    (hg : ContinuousAt g t) :
    HasDerivAt (fun x => (f t - f x) * g x) (-r * g t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h := hasDerivAt_iff_tendsto_slope.mp (hf.const_sub (f t))
  refine (h.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    (Eventually.of_forall fun x => ?_)
  simp only [slope_def_field,sub_self,zero_mul,sub_zero,div_mul_eq_mul_div]

/-- Freeze the entropy coefficients at t. The variations in those
coefficients vanish at t and only need a continuous density factor. -/
theorem implicit_differentiable {A B u y : ℝ → ℝ} (ha : 0 < A t) (hb : 0 ≤ B t)
    (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t)
    (hu : DifferentiableAt ℝ u t) (hy : ContinuousAt y t)
    (he : ∀ x, M.transform (A x) (B x) (y x) = u x) : DifferentiableAt ℝ y t := by
  have he' : ContinuousAt (fun x => Real.exp (y x)) t :=
    Real.continuous_exp.continuousAt.comp hy
  have hs : ContinuousAt (fun x => M.slope (exp (y x))) t :=
    (M.slope_deriv (exp_pos (y t)).le).continuousAt.comp (f := fun x => exp (y x)) he'
  let v := fun x => u x + (A t - A x) * y x + (B t - B x) * M.slope (exp (y x))
  have hv : DifferentiableAt ℝ v t :=
    (hu.add (difference_mul hA.hasDerivAt hy).differentiableAt).add
      (difference_mul hB.hasDerivAt hs).differentiableAt
  have hid : y = M.inverse (A t) (B t) ∘ v := by
    funext x
    have hx : v x = M.transform (A t) (B t) (y x) := by
      unfold v
      rw [← he x]
      unfold transform
      ring
    rw [Function.comp_apply,hx,M.left_inv ha hb]
  rw [hid]
  exact ((M.inverse_smooth ha hb).differentiable (by simp) _).comp t hv

end ShiftMix

end

end Existence

end JabinWang
