import JabinWang.PairIndex

/-!
# A moment bound for each pair of words

In equation (62) of Jabin and Wang, the envelope depends only on the first
argument. Collecting the occurrences of each label in the first word turns
the product into independent powers, one per particle.
-/

namespace JabinWang

open Finset MeasureTheory

variable {X : Type*} {N p : ℕ} {φ : X → X → ℝ} {g : X → ℝ} {D : ℝ}

/-- Repeated first coordinates contribute powers of the same envelope value. -/
theorem abs_pairProduct_le (I J : MultiIndex N p) (x : Fin N → X)
    (hb : ∀ a y, |φ (x a) y| ≤ g (x a)) :
    |pairProduct φ I J x| ≤ ∏ a, g (x a) ^ multiplicity I a := by
  rw [pairProduct, Finset.abs_prod]
  calc
    _ ≤ ∏ j, g (x (I j)) := prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => hb _ _)
    _ = _ := by
      simpa only [prod_const, multiplicity] using
        (prod_fiberwise' univ I (fun a => g (x a))).symm

variable [MeasurableSpace X] {μ : Measure X}

theorem measurable_pairProduct (hφ : Measurable (Function.uncurry φ)) (I J : MultiIndex N p) :
    Measurable (pairProduct φ I J) := by
  refine Finset.measurable_prod (f := fun j (x : Fin N → X) => φ (x (I j)) (x (J j)))
    univ fun j _ => ?_
  have h (i : Fin N) : Measurable (fun x : Fin N → X => x i) := measurable_pi_apply i
  exact hφ.comp ((h (I j)).prodMk (h (J j)))

variable [IsProbabilityMeasure μ]

/-- One full-measure set of first arguments controls every second argument,
including the diagonal. Lift it to the finite product coordinate by coordinate. -/
theorem ae_abs_pairProduct_le (hb : ∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x) (I J : MultiIndex N p) :
    ∀ᵐ x : Fin N → X ∂(Measure.pi fun _ => μ),
      |pairProduct φ I J x| ≤ ∏ a, g (x a) ^ multiplicity I a := by
  have h : ∀ᵐ x : Fin N → X ∂(Measure.pi fun _ => μ), ∀ a y, |φ (x a) y| ≤ g (x a) :=
    ae_all_iff.mpr fun a =>
      (measurePreserving_eval (fun _ => μ) a).quasiMeasurePreserving.ae hb
  exact h.mono fun x hx => abs_pairProduct_le I J x hx

private theorem integrable_envelope (hi : ∀ n : ℕ, Integrable (fun x => g x ^ n) μ)
    (I : MultiIndex N p) :
    Integrable (fun x : Fin N → X => ∏ a, g (x a) ^ multiplicity I a) (Measure.pi fun _ => μ) :=
  Integrable.fintype_prod (f := fun a x => g x ^ multiplicity I a) (fun a => hi (multiplicity I a))

theorem integrable_pairProduct (hφ : Measurable (Function.uncurry φ))
    (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x)
    (hi : ∀ n : ℕ, Integrable (fun x => g x ^ n) μ) (I J : MultiIndex N p) :
    Integrable (pairProduct φ I J) (Measure.pi fun _ => μ) := by
  refine (integrable_envelope hi I).mono (measurable_pairProduct hφ I J).aestronglyMeasurable
    ((ae_abs_pairProduct_le hb I J).mono fun x hx => ?_)
  have hpos : 0 ≤ ∏ a, g (x a) ^ multiplicity I a :=
    prod_nonneg fun _ _ => pow_nonneg (hg _) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hpos] using hx

/-- Equation (62). Each label contributes a factorial from its one-particle moment. -/
theorem abs_integral_pairProduct_le (hφ : Measurable (Function.uncurry φ))
    (hg : ∀ x, 0 ≤ g x) (hb : ∀ᵐ x ∂μ, ∀ y, |φ x y| ≤ g x)
    (hi : ∀ n : ℕ, Integrable (fun x => g x ^ n) μ)
    (hm : ∀ n : ℕ, (∫ x, g x ^ n ∂μ) ≤ D ^ n * n.factorial) (I J : MultiIndex N p) :
    |∫ x, pairProduct φ I J x ∂(Measure.pi fun _ => μ)| ≤
      D ^ p * (↑(∏ a, (multiplicity I a).factorial) : ℝ) := by
  calc
    _ ≤ ∫ x, |pairProduct φ I J x| ∂(Measure.pi fun _ => μ) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x : Fin N → X, ∏ a, g (x a) ^ multiplicity I a ∂(Measure.pi fun _ => μ) :=
      integral_mono_ae (integrable_pairProduct hφ hg hb hi I J).abs (integrable_envelope hi I)
        (ae_abs_pairProduct_le hb I J)
    _ = ∏ a, ∫ x, g x ^ multiplicity I a ∂μ :=
      integral_fintype_prod_eq_prod (E := fun _ => X) (fun a x => g x ^ multiplicity I a)
    _ ≤ ∏ a, D ^ multiplicity I a * ((multiplicity I a).factorial : ℝ) :=
      prod_le_prod (fun _ _ => integral_nonneg fun x => pow_nonneg (hg x) _) (fun _ _ => hm _)
    _ = _ := by rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_multiplicity, Nat.cast_prod]

end JabinWang
