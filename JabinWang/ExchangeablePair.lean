import JabinWang.LabelProjection

/-!
# Expected pair sums under exchangeable laws and their marginals
-/

namespace JabinWang

open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {N k : ℕ} {p : (Fin N → X) → ℝ} {g : X × X → ℝ} {c : ℝ}

/-- The pair function is ordered. Evenness of g is unnecessary. -/
theorem ExchangeableDensity.pair_eq (h : ExchangeableDensity μ p) {i j a b : Fin N}
    (hi : i ≠ j) (ha : a ≠ b) (g : X × X → ℝ) :
    (∫ x, p x * g (x i, x j) ∂Measure.pi fun _ => μ) =
      ∫ x, p x * g (x a, x b) ∂Measure.pi fun _ => μ := by
  let e := Equiv.swap i a
  let u := e.trans (Equiv.swap (e j) b)
  have he : e i = a := Equiv.swap_apply_left _ _
  have hu : u i = a := by
    have hc : e i ≠ e j := e.injective.ne hi
    exact (Equiv.swap_apply_of_ne_of_ne hc (he ▸ ha)).trans he
  have hv : u j = b := Equiv.swap_apply_left _ _
  have hm := (measurePreserving_piCongrLeft (fun _ : Fin N => μ) u).symm
  refine (hm.integral_comp' (fun x => p x * g (x i,x j))).symm.trans ?_
  rw [← hu,← hv]
  exact integral_congr_ae ((h u).mul (ae_eq_refl _))

/-- Mean-field scaling, retaining the diagonal. -/
noncomputable def scaledPairSum (k : ℕ) (g : X × X → ℝ) (x : Fin k → X) :=
  pairSum (fun a b => g (a,b)) x / k

theorem BoundedObservable.scaledPairSum (hg : BoundedObservable g) (k : ℕ) :
    BoundedObservable (JabinWang.scaledPairSum k g) := by
  have hi (i l : Fin k) : BoundedObservable (fun x : Fin k → X => g (x i, x l)) :=
    hg.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply l))
  have hh (i : Fin k) : BoundedObservable (fun x : Fin k → X => ∑ l, g (x i,x l)) := by
    simpa only [div_one] using BoundedObservable.sum_div
      (f := fun l (x : Fin k → X) => g (x i,x l)) (hi i) 1
  exact BoundedObservable.sum_div (f := fun i (x : Fin k → X) =>
    ∑ l, g (x i,x l)) hh _

/-- With the diagonal retained, the excess over its value c is
exactly k-1 times the common expectation on distinct labels. -/
theorem ExchangeableDensity.scaled_pair_mean (h : ExchangeableDensity μ p)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hg : BoundedObservable g) (hc : ∀ x, g (x,x) = c)
    {u v : Fin N} (hu : u ≠ v) (hk : 0 < k) (a : Fin k ↪ Fin N) :
    (∫ x, p x * scaledPairSum k g (x ∘ a) ∂Measure.pi fun _ => μ) - c =
      ((k:ℝ)-1) * (∫ x, p x * g (x u, x v) ∂Measure.pi fun _ => μ) := by
  let D := ∫ x, p x * g (x u, x v) ∂Measure.pi fun _ => μ
  have hi (i l : Fin k) : Integrable (fun x => p x * g (x (a i),x (a l)))
      (Measure.pi fun _ => μ) :=
    (hg.comp ((measurable_pi_apply (a i)).prodMk (measurable_pi_apply (a l)))).weighted
      (integrable_of_integral_eq_one hm)
  have he (i l : Fin k) :
      (∫ x, p x * g (x (a i),x (a l)) ∂Measure.pi fun _ => μ) =
        D + if l = i then c - D else 0 := by
    by_cases hl : l = i
    · subst l
      simp only [hc,integral_mul_const,hm,one_mul,if_true]
      ring
    · rw [if_neg hl,add_zero]
      exact h.pair_eq (a.injective.ne (Ne.symm hl)) hu g
  have hr (i : Fin k) :
      (∫ x, ∑ l, p x * g (x (a i),x (a l)) ∂Measure.pi fun _ => μ) =
        k * D + (c-D) := by
    rw [integral_finset_sum _ (fun l _ => hi i l)]
    simp [he, sum_add_distrib]
  simp only [scaledPairSum, pairSum, Function.comp_apply, ← mul_div_assoc, mul_sum]
  rw [integral_div, integral_finset_sum _ (fun i _ => integrable_finset_sum _
    (fun l _ => hi i l))]
  simp_rw [hr]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hk).ne']
  unfold D
  ring

/-- Any ordered selection of k labels retains precisely the fraction
(k-1)/(N-1) of the centered interaction mean. -/
theorem ExchangeableDensity.scaled_pair_marginal (h : ExchangeableDensity μ p)
    (hm : (∫ x, p x ∂Measure.pi fun _ => μ) = 1)
    (hg : BoundedObservable g) (hc : ∀ x, g (x,x) = c)
    (hN : 1 < N) (hk : 0 < k) (a : Fin k ↪ Fin N) :
    (∫ x, marginalDensity μ a p x * scaledPairSum k g x ∂Measure.pi fun _ => μ) - c =
      ((k:ℝ)-1) / ((N:ℝ)-1) *
      ((∫ x, p x * scaledPairSum N g x ∂Measure.pi fun _ => μ) - c) := by
  have hn := zero_lt_one.trans hN
  have ht : (⟨0,hn⟩ : Fin N) ≠ ⟨1,hN⟩ := by simp
  have hh := h.scaled_pair_mean hm hg hc ht hn (Function.Embedding.refl _)
  simp only [show ∀ x : Fin N → X,
    x ∘ Function.Embedding.refl _ = x from fun _ => rfl] at hh
  rw [marginalDensity_test a hm (hg.scaledPairSum k), h.scaled_pair_mean hm hg hc ht hk a, hh]
  have hs : (N:ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hN)).ne'
  field_simp

end JabinWang
