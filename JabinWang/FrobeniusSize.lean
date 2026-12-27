import JabinWang.NegativeSobolev

/-!
# Euclidean and Frobenius norms in Definition 1

In the dissipation and two-particle estimates the numerical constants
depend on the convention for the norm of a potential. Use Euclidean
length for a vector and the square root of the sum of squares for a
matrix. The infimum can be computed with everywhere bounded versions.
-/

namespace JabinWang
open MeasureTheory Finset Set

variable {d : ℕ} {ι : Type*} [Fintype ι] {A : CellAction d ι}
  {V : ι → Fin d → Cell d → ℝ} {B : ℝ}

structure FrobeniusPotential (A : CellAction d ι) (V : ι → Fin d → Cell d → ℝ)
    (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  action : IsPotential A V
  measurable : ∀ a j, Measurable (V a j)
  periodic : ∀ a j, ∀ b : Fin d → ℤ, Function.Periodic (V a j) (fun l => (b l : ℝ))
  bound : ∀ x, ∑ a, ∑ j, V a j x ^ 2 ≤ B ^ 2

def FrobeniusSize (A : CellAction d ι) (B : ℝ) : Prop :=
  ∃ V, FrobeniusPotential A V B

noncomputable def frobeniusNegativeNorm (A : CellAction d ι) : ℝ :=
  sInf {B | FrobeniusSize A B}

theorem FrobeniusPotential.entry (h : FrobeniusPotential A V B) (a : ι) (j : Fin d)
    (x : Cell d) : |V a j x| ≤ B := by
  refine le_of_sq_le_sq ?_ h.nonneg
  rw [sq_abs]
  exact (single_le_sum (f := fun k => V a k x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    ((single_le_sum (f := fun i => ∑ k, V i k x ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a)).trans (h.bound x))

theorem FrobeniusPotential.size (h : FrobeniusPotential A V B) : PotentialSize A B :=
  ⟨h.nonneg, V, h.action, fun a j =>
    ⟨h.measurable a j, h.periodic a j, ae_of_all _ (h.entry a j)⟩⟩

/-- Replace all entries together on a periodic null set. -/
theorem frobeniusSize_of_ae (hB : 0 ≤ B) (ha : IsPotential A V)
    (hm : ∀ a j, Measurable (V a j))
    (hp : ∀ a j, ∀ b : Fin d → ℤ, Function.Periodic (V a j) (fun l => (b l : ℝ)))
    (hb : ∀ᵐ x ∂torusVolume d, ∑ a, ∑ j, V a j x ^ 2 ≤ B ^ 2) :
    FrobeniusSize A B := by
  let Q := fun x => ∑ a, ∑ j, V a j x ^ 2
  let U := fun a j x => if Q x ≤ B ^ 2 then V a j x else 0
  have hQ : Measurable Q := Finset.measurable_sum _ fun a _ =>
    Finset.measurable_sum _ fun j _ => (hm a j).pow_const _
  have hper (b : Fin d → ℤ) (x : Cell d) : Q (x + fun l => (b l : ℝ)) = Q x := by
    simp only [Q, fun a j => hp a j b x]
  refine ⟨U, hB, ?_, fun a j =>
    Measurable.ite (measurableSet_le hQ measurable_const) (hm a j) measurable_const, ?_, ?_⟩
  · intro a φ hφ
    rw [ha a φ hφ]
    refine congrArg Neg.neg (sum_congr rfl fun j _ => integral_congr_ae ?_)
    filter_upwards [hb] with x hx
    rw [show U a j x = V a j x from if_pos hx]
  · intro a j b x
    simp only [U, hper, hp a j b x]
  · intro x
    by_cases hx : Q x ≤ B ^ 2
    · simpa only [U, if_pos hx] using hx
    · simp [U, hx, sq_nonneg]

theorem PotentialSize.frobenius (h : PotentialSize A B) :
    FrobeniusSize A (Real.sqrt (Fintype.card ι * (d : ℝ)) * B) := by
  obtain ⟨hB, V, ha, hb⟩ := h
  refine frobeniusSize_of_ae (by positivity) ha (fun a j => (hb a j).1)
    (fun a j => (hb a j).2.1) ?_
  have he : ∀ᵐ x ∂torusVolume d, ∀ a j, |V a j x| ≤ B :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun j => (hb a j).2.2
  filter_upwards [he] with x hx
  refine (sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun j _ =>
    show V a j x ^ 2 ≤ B ^ 2 from by simpa using pow_le_pow_left₀ (abs_nonneg _) (hx a j) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp [mul_assoc]

theorem NegSobolev.frobenius (h : NegSobolev A) : ∃ B, FrobeniusSize A B := by
  obtain ⟨B, hB⟩ := h
  exact ⟨_, hB.frobenius⟩

theorem frobeniusNegativeNorm_nonneg (A : CellAction d ι) : 0 ≤ frobeniusNegativeNorm A :=
  Real.sInf_nonneg fun _ h => h.choose_spec.nonneg

theorem FrobeniusSize.norm_le (h : FrobeniusSize A B) : frobeniusNegativeNorm A ≤ B :=
  csInf_le ⟨0, fun _ hg => hg.choose_spec.nonneg⟩ h

theorem NegSobolev.frobenius_bounds (h : NegSobolev A) :
    negativeNorm A ≤ frobeniusNegativeNorm A ∧
    frobeniusNegativeNorm A ≤ Real.sqrt (Fintype.card ι * (d : ℝ)) * negativeNorm A := by
  refine ⟨le_csInf (show {b | FrobeniusSize A b}.Nonempty from h.frobenius)
    (fun b hb => hb.choose_spec.size.norm_le), ?_⟩
  have hz : negativeNorm A ∈ closure {b | PotentialSize A b} :=
    csInf_mem_closure h ⟨0, fun _ hb => hb.1⟩
  exact closure_minimal (s := {b | PotentialSize A b})
    (t := {b | frobeniusNegativeNorm A ≤ Real.sqrt (Fintype.card ι * (d : ℝ)) * b})
    (fun _ hb => hb.frobenius.norm_le)
    (isClosed_le continuous_const (continuous_const.mul continuous_id)) hz

end JabinWang
