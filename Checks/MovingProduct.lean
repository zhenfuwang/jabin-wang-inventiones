import Checks.MovingDissipation
import JabinWang.SmoothReferenceFlux

/-!
# Independent particles with a moving marginal

Differentiate a product by freezing all other particles. This avoids
division by a marginal when deriving the joint Laplacian. The strong
equation and its entropy identity hold at any particle count.
-/

namespace JabinWang.Checks
open MeasureTheory Set Finset
open scoped RealInnerProductSpace ContDiff

variable {N d : ℕ} {a : Cell d → ℝ} {r : ℝ → Cell d → ℝ} {t c : ℝ}

theorem periodic_product (ha : PeriodicTest a) (N : ℕ) :
    JointPeriodicTest (productDensity N a) := by
  apply joint_of_periodic
  · exact contDiff_prod (f := fun i (x : Fin N → Cell d) => a (x i))
      fun i _ => ha.1.comp (contDiff_apply ℝ (Cell d) i)
  · intro b x
    exact prod_congr rfl fun i _ => ha.2 (b i) (x i)

noncomputable def otherFactors (a : Cell d → ℝ) (x : Fin N → Cell d) (i : Fin N) :=
  ∏ k ∈ Finset.univ.erase i, a (x k)

theorem product_at (a : Cell d → ℝ) (x : Fin N → Cell d) (i : Fin N) :
    a (x i) * otherFactors a x i = productDensity N a x :=
  mul_prod_erase _ (fun k => a (x k)) (Finset.mem_univ i)

theorem product_update (a : Cell d → ℝ) (x : Fin N → Cell d) (i : Fin N) :
    (fun y => productDensity N a (Function.update x i y)) =
      fun y => a y * otherFactors a x i := by
  funext y
  rw [← product_at a (Function.update x i y) i, Function.update_self]
  refine congrArg (a y * ·) (prod_congr rfl fun k hk => ?_)
  rw [Function.update_of_ne (mem_erase.mp hk).1]

private theorem partial_factor (ha : PeriodicTest a) (j : Fin d) (b : ℝ) :
    cellPartial j (fun x => a x * b) = fun x => cellPartial j a x * b := by
  funext x
  rw [cellPartial, fderiv_mul_const (ha.1.differentiable (by simp) x),
    ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem product_partials (ha : PeriodicTest a) (x : Fin N → Cell d) (i : Fin N) (j : Fin d) :
    jointPartial i j (productDensity N a) x = cellPartial j a (x i) * otherFactors a x i ∧
      jointPartial i j (jointPartial i j (productDensity N a)) x =
        cellPartial j (cellPartial j a) (x i) * otherFactors a x i := by
  have hp := periodic_product ha N
  have h₁ : (fun y => jointPartial i j (productDensity N a) (Function.update x i y)) =
      fun y => cellPartial j a y * otherFactors a x i := by
    funext y
    rw [← joint_update_partial hp, product_update, partial_factor ha]
  have h₂ := joint_update_partial (partial_joint hp i j) x i j (x i)
  rw [h₁, partial_factor (ha.partial j), Function.update_eq_self] at h₂
  exact ⟨by simpa only [Function.update_eq_self] using congrFun h₁ (x i), h₂.symm⟩

noncomputable def tensor (N : ℕ) (r : ℝ → Cell d → ℝ) (s : ℝ) := productDensity N (r s)

theorem moving_tensor (hr : SmoothReference r t c) (hc : 0 < c) (N : ℕ) :
    MovingDensity (tensor N r) t := by
  constructor
  · change ContDiff ℝ ∞ (fun z : ℝ × (Fin N → Cell d) => ∏ i, r z.1 (z.2 i))
    exact contDiff_prod (f := fun i (z : ℝ × (Fin N → Cell d)) => r z.1 (z.2 i))
      fun i _ => hr.smooth.comp (contDiff_fst.prodMk
        ((contDiff_apply ℝ (Cell d) i).comp contDiff_snd))
  · intro s hs
    refine ⟨periodic_product (hr.slice s) N, fun x => ?_, integral_productDensity N (hr.mass s hs)⟩
    change 0 < ∏ i, r s (x i)
    exact prod_pos fun i _ => hc.trans_le (hr.lower s hs (x i))

theorem tensor_time (hr : SmoothReference r t c) (x : Fin N → Cell d) (s : ℝ) :
    deriv (fun u => tensor N r u x) s =
      ∑ i, otherFactors (r s) x i * deriv (fun u => r u (x i)) s := by
  have h (i : Fin N) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun u => r u (x i)) (deriv (fun u => r u (x i)) s) s :=
    ((hr.smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) s).hasDerivAt
  exact (HasDerivAt.fun_finset_prod (f := fun i u => r u (x i)) h).deriv

end JabinWang.Checks
