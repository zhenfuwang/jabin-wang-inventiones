import JabinWang.IteratedApproximation

/-!
# Diagonal selection for two families of particle tests
-/

namespace JabinWang
open MeasureTheory Set Filter

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure X} {N d : ℕ} {ρ : ℝ → (Fin N → X) → ℝ} {s : ℝ}
  {r : ℝ → X → ℝ} {P : ℝ → InteractionFields X d} {e : Fin d → E}
  {R : ReferenceEquation X E} {A : LiouvilleTests X E N d}

set_option maxHeartbeats 500000 in
/-- The inner index may depend on the endpoint. All candidate tests
belong to one countable family independent of that choice. -/
theorem LogTestClosure.of_iterated (S : ℕ → ℕ → ParticleTest X E d)
    (hρ : ∀ q ∈ ({0, s} : Set ℝ), Measurable (ρ q) ∧ ∀ x, 0 ≤ ρ q x)
    (hr : ∀ q ∈ ({0, s} : Set ℝ), ∀ x, 0 < r q x)
    (hadm : ∀ n m, A.admissible ((S n m).lift N))
    (hblock : ∀ n m i k, A.hessian ((S n m).lift N) i k = (S n m).hessian k ∘ timePosition i)
    (htr : ∀ q ∈ ({0, s} : Set ℝ), ∀ i : Fin N,
      IteratedApproximation (((Measure.pi (fun _ : Fin N => ν)).withDensity
        (fun x => ENNReal.ofReal (ρ q x))).map (fun x => x i)) 1
        (fun n m => (S n m).value q) (fun x => Real.log (r q x)))
    (hder : ∀ i : Fin N,
      let μ := (particleLaw (Measure.pi fun _ => ν) ρ s).map (timePosition i)
      let T := ParticleTest.logData r P e R
      IteratedApproximation μ 1 (fun n m => (S n m).dt) T.dt ∧
      IteratedApproximation μ 2 (fun n m => (S n m).grad) T.grad ∧
      ∀ k, IteratedApproximation μ 1 (fun n m => (S n m).hessian k) (T.hessian k)) :
    LogTestClosure ν ρ r P e R A s := by
  have hu (n : ℕ) : ∀ᶠ m in atTop, ∀ i : Fin N,
      (htr 0 (by simp) i).close n m ∧ (htr s (by simp) i).close n m ∧
      (hder i).1.close n m ∧ (hder i).2.1.close n m ∧
      ∀ k, ((hder i).2.2 k).close n m := by
    refine eventually_all.mpr fun i => ?_
    exact ((htr 0 (by simp) i).eventually_close n).and
      (((htr s (by simp) i).eventually_close n).and (((hder i).1.eventually_close n).and
        (((hder i).2.1.eventually_close n).and
          (eventually_all.mpr fun k => ((hder i).2.2 k).eventually_close n))))
  choose j hj using fun n => (hu n).exists
  refine LogTestClosure.of_marginals (fun n => S n (j n)) hρ hr
    (fun n => hadm n _) (fun n => hblock n _) ?_ ?_
  · intro q hq i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with hq | hq <;> subst q
    · exact (htr 0 (by simp) i).diagonal (j := j) le_rfl fun n => (hj n i).1
    · exact (htr s (by simp) i).diagonal (j := j) le_rfl fun n => (hj n i).2.1
  · intro i
    exact ⟨(hder i).1.diagonal (j := j) le_rfl (fun n => (hj n i).2.2.1),
      (hder i).2.1.diagonal (j := j) (by norm_num) (fun n => (hj n i).2.2.2.1),
      fun k => ((hder i).2.2 k).diagonal (j := j) le_rfl (fun n => (hj n i).2.2.2.2 k)⟩

end JabinWang
