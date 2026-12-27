import JabinWang.ExistenceConfiguration
import JabinWang.DensityKL

/-!
# Initial data and the supporting entropy inequality
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}

structure Initial (N d : ℕ) where
  p : Config N d → ℝ
  measurable : Measurable p
  nonneg : ∀ᵐ x ∂base N d, 0 ≤ p x
  mass : (∫ x, p x ∂base N d) = 1
  finite : absoluteKL (base N d) p ≠ ⊤

theorem entropy_formula {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    {p : X → ℝ} (hp : ∀ᵐ x ∂m, 0 ≤ p x) (hm : (∫ x, p x ∂m) = 1) :
    (absoluteKL m p ≠ ⊤ ↔ Integrable (fun x => entropy (p x)) m) ∧
      (absoluteKL m p).toReal = ∫ x, entropy (p x) ∂m := by
  have hi : Integrable p m := by
    by_contra hn
    exact (hm.trans_ne one_ne_zero) (integral_undef hn)
  have hk : Integrable (fun x => p x - 1) m := hi.sub (integrable_const _)
  have hz : (∫ x, p x - 1 ∂m) = 0 := by
    rw [integral_sub hi (integrable_const _)]
    simp [hm]
  have he : (fun x => entropy (p x)) = fun x => p x * Real.log (p x) - (p x - 1) := by
    funext x
    unfold entropy
    ring
  rw [he, (absoluteKL_formula hp hm).1, (absoluteKL_formula hp hm).2]
  have hiff : Integrable (fun x => p x * Real.log (p x)) m ↔
      Integrable (fun x => p x * Real.log (p x) - (p x - 1)) m := by
    refine ⟨fun h => h.sub hk, fun h => ?_⟩
    have hv : Integrable (fun x => p x * Real.log (p x) - (p x - 1) + (p x - 1)) m :=
      h.add hk
    simpa only [sub_add_cancel] using hv
  refine ⟨hiff, ?_⟩
  by_cases h : Integrable (fun x => p x * Real.log (p x)) m
  · rw [integral_sub h hk, hz, sub_zero]
  rw [integral_undef h, integral_undef (mt hiff.mpr h)]

namespace Initial
variable (P : Initial N d)

noncomputable def S := (absoluteKL (base N d) P.p).toReal

theorem integrable : Integrable P.p (base N d) := by
  by_contra hn
  exact (P.mass.trans_ne one_ne_zero) (integral_undef hn)

theorem entropy_integrable : Integrable (fun x => entropy (P.p x)) (base N d) :=
  (entropy_formula P.nonneg P.mass).1.mp P.finite

theorem integral_entropy : (∫ x, entropy (P.p x) ∂base N d) = P.S :=
  (entropy_formula P.nonneg P.mass).2.symm

end Initial

end JabinWang.Existence
