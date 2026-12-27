import JabinWang.PairAddition
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The linear space of two-particle tests

The time envelope is a witness to membership. Rescaling by any
positive upper bound for its L² norm yields a unit test for (10).
-/

namespace JabinWang
open MeasureTheory Set

variable {d : ℕ} {t : ℝ}
  {φ ψ : ℝ → (Fin 2 → Cell d) → ℝ}
  {D H : Fin d → ℝ → (Fin 2 → Cell d) → ℝ} {M P : ℝ → ℝ}

namespace PairRegular

theorem memLp (h : PairRegular φ D M t) :
    MemLp M 2 (volume.restrict (Ioc 0 t)) :=
  (memLp_two_iff_integrable_sq h.envelope.aestronglyMeasurable).mpr h.square

theorem add (h : PairRegular φ D M t) (k : PairRegular ψ H P t) :
    PairRegular (φ + ψ) (D + H) (M + P) t :=
  ⟨h.measurable.add k.measurable, fun j => (h.gradient j).add (k.gradient j),
    h.envelope.add k.envelope, (h.memLp.add k.memLp).integrable_sq,
    (h.slice.and k.slice).mono fun _ hu => hu.1.add hu.2⟩

theorem smul (h : PairRegular φ D M t) (r : ℝ) :
    PairRegular (r • φ) (r • D) (|r| • M) t :=
  ⟨h.measurable.const_mul _, fun j => (h.gradient j).const_mul _, h.envelope.const_mul _,
    (h.memLp.const_smul |r|).integrable_sq, h.slice.mono fun _ hu => hu.smul r⟩

theorem normalize (h : PairRegular φ D M t) {B : ℝ} (hb : 0 < B)
    (hi : (∫ u in Ioc 0 t, M u ^ 2) ≤ B ^ 2) :
    PairSobolev (B⁻¹ • φ) (B⁻¹ • D) (|B⁻¹| • M) t := by
  refine ⟨h.smul _, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs, inv_pow, integral_const_mul]
  rw [inv_mul_le_iff₀ (by positivity : 0 < B ^ 2), mul_one]
  exact hi

end PairRegular

/-- The test space allows every square-integrable time envelope. -/
def pairTestSpace (d : ℕ) (t : ℝ) : Submodule ℝ (ℝ → (Fin 2 → Cell d) → ℝ) where
  carrier := {φ | ∃ D M, PairRegular φ D M t}
  add_mem' := by
    rintro _ _ ⟨D, M, h⟩ ⟨H, P, k⟩
    exact ⟨_, _, h.add k⟩
  zero_mem' := by
    refine ⟨0, 0, measurable_const, fun _ => measurable_const, measurable_const, ?_, ?_⟩
    · simp
    refine ae_of_all _ fun _ => ⟨le_rfl, measurable_const, fun _ => measurable_const,
      fun _ _ => rfl, ?_, ?_⟩
    · intro j g hg hs
      simp
    · simp
  smul_mem' := by
    rintro r _ ⟨D, M, h⟩
    exact ⟨_, _, h.smul r⟩

theorem mem_pairTestSpace : φ ∈ pairTestSpace d t ↔ ∃ D M, PairRegular φ D M t := Iff.rfl

end JabinWang
