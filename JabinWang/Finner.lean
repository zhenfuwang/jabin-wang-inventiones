import JabinWang.FinnerStep

/-!
# Finner's inequality for a uniform cover

The tests may overlap. If each coordinate occurs in k tests, their sum
divided by k has log moment bounded by the sum of their log moments
divided by k. This is the form needed for equation (12).
-/

namespace JabinWang
open MeasureTheory Function Finset

variable {X : Type*} {N k : ℕ}

private theorem constant_of_update {f : (Fin N → X) → ℝ}
    (h : ∀ i x y, f (update x i y) = f x) (y : Fin N → X) :
    f = fun _ => f y := by
  have he (s : Finset (Fin N)) : ∀ x, (∀ j ∉ s, x j = y j) → f x = f y := by
    induction s using Finset.induction_on with
    | empty =>
      exact fun x hx => congrArg f (funext fun j => hx j (notMem_empty _))
    | @insert i s _ ih =>
      intro x hx
      rw [← h i x (y i)]
      apply ih
      intro j hj
      by_cases he : j = i
      · subst j
        simp
      rw [update_of_ne he]
      exact hx j (by simp [he, hj])
  exact funext fun x => he univ x fun j hj => (hj (mem_univ _)).elim

variable [MeasurableSpace X] {ι : Type*} [Fintype ι] {S : Fin N → Finset ι}
  {f : ι → (Fin N → X) → ℝ}

private theorem logMoment_cover_aux (μ : Measure X) [IsProbabilityMeasure μ] (hk : 0 < k)
    (hs : ∀ i, (S i).card = k) (A : Finset (Fin N)) (hf : ∀ a, BoundedObservable (f a))
    (hdep : ∀ i a, i ∉ A ∨ a ∉ S i → ∀ x y, f a (update x i y) = f a x) :
    logMoment (Measure.pi fun _ => μ) (fun x => (∑ a, f a x) / k) ≤
      (∑ a, logMoment (Measure.pi fun _ => μ) (f a)) / k := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨x, _⟩ := (ae_of_all μ (fun _ => trivial)).exists
    have he (a) : f a = fun _ => f a (fun _ => x) :=
      constant_of_update (fun i => hdep i a (Or.inl (notMem_empty _))) _
    let b := fun a => f a (fun _ => x)
    have he' : f = fun a _ => b a := funext he
    rw [he']
    simp only [logMoment_const, le_refl]
  | @insert i A hi ih =>
    refine (logMoment_step μ i hk (hs i) hf (fun a ha => hdep i a (Or.inr ha))).trans ?_
    have h := ih (fun a => (hf a).average μ i) (by
      intro j a hor x y
      by_cases hji : j = i
      · subst j
        exact logAverage_update μ i (f a) x y
      have ha : j ∉ insert i A ∨ a ∉ S j := hor.imp_left fun hj => by simp [hj, hji]
      simp only [logAverage, update_comm hji, hdep j a ha])
    simpa only [fun a => logMoment_average μ i (hf a)] using h

theorem logMoment_cover (μ : Measure X) [IsProbabilityMeasure μ] (hk : 0 < k)
    (hs : ∀ i, (S i).card = k) (hf : ∀ a, BoundedObservable (f a))
    (hdep : ∀ i a, a ∉ S i → ∀ x y, f a (update x i y) = f a x) :
    logMoment (Measure.pi fun _ => μ) (fun x => (∑ a, f a x) / k) ≤
      (∑ a, logMoment (Measure.pi fun _ => μ) (f a)) / k :=
  logMoment_cover_aux μ hk hs univ hf fun i a h => hdep i a (h.resolve_left
    (not_not.mpr (mem_univ i)))

end JabinWang
