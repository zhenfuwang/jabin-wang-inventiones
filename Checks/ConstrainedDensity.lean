import Checks.Parity

/-!
# A parity constraint on a nonuniform product law
-/

namespace JabinWang.Checks.Parity
open MeasureTheory Real Set Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

variable {N k : ℕ} {r : Cell 2 → ℝ} {T t : ℝ}

/-- Impose the parity constraint on top of a positive product law. -/
noncomputable def constrained (r : Cell 2 → ℝ) (N : ℕ) (x : Fin N → Cell 2) :=
  initial N x * productDensity N r x

theorem expand (r : Cell 2 → ℝ) (N : ℕ) (x : Fin N → Cell 2) :
    constrained r N x =
      productDensity N r x + productDensity N (fun y => spin y * r y) x := by
  unfold constrained initial productDensity
  rw [add_mul, one_mul, Finset.prod_mul_distrib]

theorem spin_integrable (hr : Integrable r (torusVolume 2)) :
    Integrable (fun x => spin x * r x) (torusVolume 2) := by
  refine hr.bdd_mul spin_measurable.aestronglyMeasurable ⟨1, fun x => ?_⟩
  rw [Real.norm_eq_abs, ← sqrt_sq_eq_abs, spin_sq, sqrt_one]

theorem constrained_nonneg (hp : ∀ x, 0 < r x) (N : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ => torusVolume 2), 0 ≤ constrained r N x :=
  (nonneg N).mono fun x hx => mul_nonneg hx (Finset.prod_nonneg fun i _ => (hp (x i)).le)

theorem constrained_mass (hr : Integrable r (torusVolume 2))
    (hm : ∫ x, r x ∂torusVolume 2 = 1) (hs : ∫ x, spin x * r x ∂torusVolume 2 = 0)
    (hN : 0 < N) : (∫ x, constrained r N x ∂Measure.pi fun _ => torusVolume 2) = 1 := by
  let m := Measure.pi fun _ : Fin N => torusVolume 2
  have hi : Integrable (productDensity N r) m :=
    Integrable.fintype_prod (f := fun _ => r) fun _ => hr
  have hj : Integrable (productDensity N (fun y => spin y * r y)) m :=
    Integrable.fintype_prod (f := fun _ => fun y => spin y * r y) fun _ => spin_integrable hr
  simp only [expand]
  rw [integral_add hi hj, integral_productDensity _ hm]
  unfold productDensity m
  rw [integral_fintype_prod_eq_pow (fun y => spin y * r y), Fintype.card_fin, hs, zero_pow hN.ne', add_zero]

theorem constrained_symmetric (r : Cell 2 → ℝ) (N : ℕ) :
    ExchangeableDensity (torusVolume 2) (constrained r N) := by
  intro e
  exact (exchangeable N e).mul (productDensity_exchangeable (torusVolume 2) r N e)

theorem constrained_vacuum (hp : ∀ x, 0 < r x) (hN : 0 < N) :
    (Measure.pi fun _ => torusVolume 2).real {x | constrained r N x = 0} = 1 / 2 := by
  have hz (x : Fin N → Cell 2) : productDensity N r x ≠ 0 :=
    (show 0 < productDensity N r x from Finset.prod_pos fun i _ => hp (x i)).ne'
  simpa only [constrained, mul_eq_zero, hz, or_false] using vacuum hN

end JabinWang.Checks.Parity
