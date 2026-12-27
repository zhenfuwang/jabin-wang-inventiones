import Checks.LabelMoment
import JabinWang.Proposition1

/-!
# A fixed ordered pair need not obey (10) for arbitrary initial data
-/

namespace JabinWang
namespace Checks.Labels
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

variable (a : Fin 2 ↪ Fin N)

/-- The right hand side of (10) for this specific initial density. -/
noncomputable def allowance :=
  1 + 1 + fisherBudget N
    (logPairing (Measure.pi fun _ => torusVolume 2) (initial a) (initial a)) kernel 0 diffusivity 1

theorem allowance_le (hn : 100000 ≤ N) : allowance a ≤ 11 / 5 := by
  have hN : (100000 : ℝ) ≤ N := by exact_mod_cast hn
  have hpos : 0 < (N : ℝ) * diffusivity := by
    unfold diffusivity
    linarith
  have hsmall : 2 / (N * diffusivity) ≤ 1 / 5 := by
    rw [div_le_iff₀ hpos]
    unfold diffusivity
    linarith
  have he := mul_le_of_le_one_right (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le)
    (initial_entropy a).2
  have hz : divergenceSize (0 : Cell 2 → ℝ) = 0 := by simp [divergenceSize]
  simp only [allowance,fisherBudget,divergence.frobenius_zero,hz,
    zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero]
  linarith

theorem violation (hn : 100000 ≤ N) {ρ : ℝ → (Fin N → Cell 2) → ℝ}
    (h : EntropySolution ρ shearBasis 0 0 kernel diffusivity 1)
    (hi : ρ 0 =ᵐ[Measure.pi fun _ => torusVolume 2] initial a) :
    let I := pairKernelNorm (marginalLaw ρ 1 a) (fun _ _ => 1) kernel
    12 / 5 < I ∧ allowance a < 1 / frobeniusNegativeNorm kernel * I ∧
      frobeniusNegativeNorm kernel * allowance a < I := by
  intro I
  have hl : 12 / 5 < I := action_lower h hi
  have hu := allowance_le a hn
  have hk := potential.norm_le
  have hi' : 0 ≤ I := by linarith
  have ha : allowance a < I := by linarith
  refine ⟨hl,ha.trans_le ?_,?_⟩
  · exact le_mul_of_one_le_left hi' ((one_le_div norm_pos).mpr hk)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu norm_pos.le)
    ((mul_le_of_le_one_left (by norm_num : (0 : ℝ) ≤ 11 / 5) hk).trans_lt (by linarith))

/-- Removing the symmetry convention from the individual pair bound
would make even the existence statement false. This smooth initial
density has solutions, and every solution violates the proposed bound
for the specified pair and the constant unit test. -/
theorem counterexample (hn : 100000 ≤ N) :
    (∀ x, 0 < initial a x) ∧
    ¬ ExchangeableDensity (torusVolume 2) (initial a) ∧
    (∃ ρ w, Proposition1Solution (initial a) ρ w shearBasis 0 0 kernel diffusivity diffusivity 1) ∧
    (∀ ρ, EntropySolution ρ shearBasis 0 0 kernel diffusivity 1 →
      ρ 0 =ᵐ[Measure.pi fun _ => torusVolume 2] initial a →
      allowance a < 1 / frobeniusNegativeNorm kernel *
        pairKernelNorm (marginalLaw ρ 1 a) (fun _ _ => 1) kernel) := by
  have hN : 0 < N := lt_of_lt_of_le (by decide) hn
  obtain ⟨ρ,w,h⟩ := proposition1 hN one_pos positive le_rfl (EuclideanSpace.basisFun (Fin 2) ℝ)
    membership divergence.div_mem (zero_field shearBasis) MemLp.zero
    (ae_of_all _ fun x => (initial_pos a x).le) (initial_mass a) (initial_entropy a).1
  refine ⟨initial_pos a,?_,⟨ρ,w,h⟩,fun _ hs hi => (violation a hn hs hi).2.1⟩
  intro hx
  have hu := (h.ten unit_test 1 (right_mem_Icc.mpr zero_le_one)).individual hx a
  exact (violation a hn ⟨w,h.toCompactEntropySolution⟩ h.initial_law).2.1.not_ge hu.2

end Checks.Labels
end JabinWang
