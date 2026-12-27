import JabinWang.TensorComparison
import JabinWang.TensorPartial

/-!
# A derivative lower bound from a test in one particle
-/

namespace JabinWang
open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace

variable {N k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p q g f : Cell d → ℝ} {r : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {j : Fin d} {t s L : ℝ}

/-- An absolute-value test for one coordinate yields a lower bound
involving the product law on all remaining coordinates. -/
theorem tensorPartial_lower {A B : ℝ} (hp : Integrable p (torusVolume d)) (hp' : ∀ x, 0 < p x)
    (hq : Integrable q (torusVolume d)) (hq' : ∀ x, 0 < q x)
    (hg : Integrable g (torusVolume d)) (hf : Integrable f (torusVolume d))
    (hb : ∀ a b : ℝ, L * |a * A - b * B| ≤ ∫ x, |a * g x - b * f x| ∂torusVolume d)
    (i : Fin (k+1)) :
    L * (∫ y, |productDensity k p y * A - productDensity k q y * B| ∂Measure.pi fun _ => torusVolume d) ≤
      ∫ x, |tensorPartial p g i x - tensorPartial q f i x| ∂Measure.pi fun _ => torusVolume d := by
  let m := torusVolume d
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Cell d) i).symm
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => m) i).symm
  have ha (r : Cell d → ℝ) (hr : ∀ x, 0 < r x) (z : Cell d × (Fin k → Cell d)) :
      otherFactors r (e z) i = productDensity k r z.2 := by
    have hj : (e z) i = z.1 := by
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_apply_same]
    apply mul_left_cancel₀ (hr z.1).ne'
    calc
      _ = productDensity (k+1) r (e z) := by rw [← product_at r _ i, hj]
      _ = _ := productDensity_insert r i z
  have h1 := integrable_tensorPartial hp hg i
  have h2 := integrable_tensorPartial hq hf i
  have hi : Integrable (fun z => |tensorPartial p g i (e z) - tensorPartial q f i (e z)|)
      (m.prod (Measure.pi fun _ => m)) :=
    he.integrable_comp_of_integrable (h1.sub h2).abs
  have hj : Integrable (productDensity k p) (Measure.pi fun _ => m) :=
    Integrable.fintype_prod (f := fun _ => p) fun _ => hp
  have hk : Integrable (productDensity k q) (Measure.pi fun _ => m) :=
    Integrable.fintype_prod (f := fun _ => q) fun _ => hq
  rw [← he.integral_comp', integral_prod_symm _ hi, ← integral_const_mul]
  refine integral_mono (((hj.mul_const A).sub (hk.mul_const B)).abs.const_mul L) hi.integral_prod_right fun y => ?_
  refine (hb (productDensity k p y) (productDensity k q y)).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have heq : (e (x,y)) i = x := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_apply_same]
  change |productDensity k p y * g x - productDensity k q y * f x| =
    |tensorPartial p g i (e (x,y)) - tensorPartial q f i (e (x,y))|
  rw [tensorPartial, tensorPartial, heq, ha p hp', ha q hq', mul_comm (g x), mul_comm (f x)]

end JabinWang
