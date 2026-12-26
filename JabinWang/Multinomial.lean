import JabinWang.MultiIndex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Counting multi-indices with prescribed multiplicities

For Lemma 8, temporarily distinguish the occurrences of each label by numbering them.
A multi-index with numbered occurrences is a bijection from these occurrences to the
positions. Forgetting the numbers divides the count by a factorial for each label.
-/

namespace JabinWang

open Finset

variable {q p : ℕ} {a : Fin q → ℕ}

private abbrev NumberedIndices (p : ℕ) (a : Fin q → ℕ) :=
  Σ I : {I : MultiIndex q p // multiplicity I = a}, ∀ i, Fin (a i) ≃ {k // I.val k = i}

/-- Place each numbered occurrence at its assigned position. -/
private def place (x : NumberedIndices p a) : (Σ i, Fin (a i)) ≃ Fin p :=
  (Equiv.sigmaCongrRight x.2).trans (Equiv.sigmaFiberEquiv x.1.val)

/-- A placement restricts to a bijection for each label. -/
private noncomputable def positions (e : (Σ i, Fin (a i)) ≃ Fin p) (i : Fin q) :
    Fin (a i) ≃ {k // (e.symm k).1 = i} := by
  refine Equiv.ofBijective (fun t => ⟨e ⟨i, t⟩, by simp⟩) ⟨?_, ?_⟩
  · intro s t h
    exact eq_of_heq (Sigma.mk.inj (e.injective (congrArg Subtype.val h))).2
  · rintro ⟨k, hk⟩
    obtain ⟨⟨j, t⟩, rfl⟩ := e.surjective k
    simp only [Equiv.symm_apply_apply] at hk
    subst j
    exact ⟨t, rfl⟩

private theorem place_bijective : Function.Bijective (place (p := p) (a := a)) := by
  constructor
  · rintro ⟨I, u⟩ ⟨J, v⟩ h
    have hIJ : I = J := by
      apply Subtype.ext
      funext k
      exact congrArg (fun e : (Σ i, Fin (a i)) ≃ Fin p => (e.symm k).1) h
    subst J
    apply congrArg (Sigma.mk I)
    funext i
    apply Equiv.ext
    intro t
    exact Subtype.ext (Equiv.congr_fun h ⟨i, t⟩)
  · intro e
    have ha : multiplicity (fun k => (e.symm k).1) = a := by
      funext i
      simpa [Fintype.card_subtype, multiplicity] using (Fintype.card_congr (positions e i)).symm
    exact ⟨⟨⟨_, ha⟩, positions e⟩, Equiv.ext fun _ => rfl⟩

private theorem card_numberedIndices (p : ℕ) (a : Fin q → ℕ) :
    Fintype.card (NumberedIndices p a) =
      #{I : MultiIndex q p | multiplicity I = a} * ∏ i, (a i).factorial := by
  unfold NumberedIndices
  rw [Fintype.card_sigma]
  have hcount (I : {I : MultiIndex q p // multiplicity I = a}) :
      Fintype.card (∀ i, Fin (a i) ≃ {k // I.val k = i}) = ∏ i, (a i).factorial := by
    rw [Fintype.card_pi]
    refine prod_congr rfl fun i _ => ?_
    have h : Fintype.card (Fin (a i)) = Fintype.card {k // I.val k = i} := by
      rw [Fintype.card_fin, Fintype.card_subtype]
      exact (congrFun I.property i).symm
    rw [Fintype.card_equiv (Fintype.equivOfCardEq h), Fintype.card_fin]
  simp_rw [hcount]
  rw [sum_const, card_univ, Fintype.card_subtype, smul_eq_mul]

/-- Lemma 8. The number of words with signature `a` is the multinomial coefficient. -/
theorem card_multiplicity (ha : ∑ i, a i = p) :
    #{I : MultiIndex q p | multiplicity I = a} = Nat.multinomial univ a := by
  have h : Fintype.card (Σ i, Fin (a i)) = Fintype.card (Fin p) := by
    simp [ha]
  apply Nat.eq_of_mul_eq_mul_right (Nat.prod_factorial_pos univ a)
  rw [← card_numberedIndices, Fintype.card_congr (Equiv.ofBijective place place_bijective),
    Fintype.card_equiv (Fintype.equivOfCardEq h), h, Fintype.card_fin,
    mul_comm (Nat.multinomial univ a), Nat.multinomial_spec, ha]

/-- The factorial quotient in the statement of Lemma 8. -/
theorem card_multiplicity_eq_factorial (ha : ∑ i, a i = p) :
    #{I : MultiIndex q p | multiplicity I = a} = p.factorial / ∏ i, (a i).factorial := by
  rw [card_multiplicity ha, Nat.multinomial, ha]

/-- Equation (47). Summing over all signatures recovers the count of all multi-indices. -/
theorem sum_multinomial (q p : ℕ) :
    ∑ a ∈ piAntidiag (univ : Finset (Fin q)) p, Nat.multinomial univ a = q ^ p := by
  simpa using (Finset.sum_pow_eq_sum_piAntidiag univ (fun _ : Fin q => (1 : ℕ)) p).symm

end JabinWang
