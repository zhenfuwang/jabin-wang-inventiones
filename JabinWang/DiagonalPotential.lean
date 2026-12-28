import JabinWang.FrobeniusSize
import JabinWang.DiagonalVersion

/-!
# Zero diagonal representatives at the original potential bound
-/

namespace JabinWang

open MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d N : ℕ} {ι : Type*} [Fintype ι] {A : CellAction d ι} {B : ℝ}
  {V : ι → Fin d → Cell d → ℝ}

/-- A bounded potential with a common Frobenius bound. Setting it to
zero on the lattice lets us include the diagonal in empirical means. -/
structure DiagonalPotential (A : CellAction d ι) (V : ι → Fin d → Cell d → ℝ) (B : ℝ) : Prop
    extends FrobeniusPotential A V B where
  zero : ∀ a j, V a j 0 = 0

/-- Use a single cutoff for all entries. In particular this operation
does not replace the Euclidean norm by a componentwise bound. -/
theorem FrobeniusSize.diagonal (ha : FrobeniusSize A B) :
    ∃ V, DiagonalPotential A V B := by
  obtain ⟨V,h⟩ := ha
  cases isEmpty_or_nonempty (Fin d) with
  | inl he => exact ⟨V,h,fun _ j => isEmptyElim j⟩
  | inr hn =>
    obtain ⟨χ,hm,hp,hb,hz,he⟩ := periodic_zero_version (d := d)
      (f := fun _ => (1 : ℝ)) zero_le_one measurable_const
        (fun _ _ => rfl) (ae_of_all _ fun _ => by simp)
    let W := fun a j x => χ x * V a j x
    refine ⟨W,⟨h.nonneg,?_,fun a j => hm.mul (h.measurable a j),?_,?_⟩,?_⟩
    · intro a φ hφ
      rw [h.action a φ hφ]
      refine congrArg Neg.neg (sum_congr rfl fun j _ => integral_congr_ae ?_)
      filter_upwards [he] with x hx
      simp only [W,hx,one_mul]
    · intro a j b x
      simp only [W,hp b x,h.periodic a j b x]
    · intro x
      refine le_trans (sum_le_sum fun a _ => sum_le_sum fun j _ => ?_) (h.bound x)
      apply sq_le_sq.mpr
      simp only [W,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb x)
    · intro a j
      simp [W,hz]

/-- Apply a closed estimate at the infimum in Definition 1. The proof
does not require the infimum to be attained. -/
theorem NegSobolev.diagonal_bound (ha : NegSobolev A) {C : ℝ → ℝ} {I : ℝ}
    (hc : Continuous C) (h : ∀ {B V}, DiagonalPotential A V B → I ≤ C B) :
    I ≤ C (frobeniusNegativeNorm A) := by
  have hz : frobeniusNegativeNorm A ∈ closure {B | FrobeniusSize A B} :=
    csInf_mem_closure ha.frobenius ⟨0,fun _ hb => hb.choose_spec.nonneg⟩
  refine closure_minimal (s := {B | FrobeniusSize A B}) (t := {B | I ≤ C B})
    ?_ (isClosed_le continuous_const hc) hz
  intro B hb
  obtain ⟨V,hV⟩ := FrobeniusSize.diagonal hb
  exact h hV
end JabinWang
