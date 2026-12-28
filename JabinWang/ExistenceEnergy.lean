import JabinWang.ExistenceEvolution
import JabinWang.ExistenceProductionPrefix
import JabinWang.ExistenceFisher
import JabinWang.ExtendedDissipation

/-!
# The extended entropy inequality of Definition 2
-/

namespace JabinWang.Existence
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {N d : ℕ} {T s : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace System
variable (L : System d E)
  {P : Initial N d} {v : Population N d T}

/-- The estimates needed for entropy dissipation. They can be
preserved in a limit even when the external drift changes. -/
structure Estimates (P : Initial N d) (T : ℝ) (v : Population N d T) : Prop where
  finite : v.FiniteCost
  gradient : Gradient v
  mass : ∀ᵐ s ∂volume.restrict (Ioc 0 T), slice (base N d) v.p s = 1
  energy : ∀ᵐ s ∂volume.restrict (Ioc 0 T), slice (base N d) v.H s +
    (∫ r in Ioc 0 s, slice (base N d) ((L.production N T).value v) r) ≤ P.S

namespace Estimates
variable {L}

theorem probability (h : L.Estimates P T v) : ProbabilityData (density P v) T :=
  density_probability P v h.mass

theorem kernel_inequality (h : L.Estimates P T v) (hs : s ∈ Ioc 0 T)
    (hm : slice (base N d) v.p s = 1)
    (he : slice (base N d) v.H s +
      (∫ r in Ioc 0 s, slice (base N d) ((L.production N T).value v) r) ≤ P.S) :
    KernelDissipation (density P v) (L.vector v) L.f L.κ L.σ s := by
  have hn : ∀ᵐ x ∂base N d, 0 ≤ v.p (s,x) := ae_of_all _ fun x => v.nonneg _
  have hh : logPairing (base N d) (density P v s) (density P v s) =
      slice (base N d) v.H s := by
    rw [density_positive_time _ _ hs.1]
    exact ((absoluteKL_formula hn hm).2.symm.trans (entropy_formula hn hm).2)
  have hi : logPairing (base N d) (density P v 0) (density P v 0) = P.S := by
    rw [density_initial]
    exact (absoluteKL_formula P.nonneg P.mass).2.symm
  rw [L.production_prefix h.finite h.gradient hs.2] at he
  dsimp only [KernelDissipation]
  rw [hh, hi, L.fisher_identity P h.finite hs.2, density_law P v s]
  linarith only [he]

theorem dissipation (h : L.Estimates P T v) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ExtendedDissipation (density P v) (L.vector v) L.f L.κ L.σ s := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h.mass, h.energy,
      h.finite.entropy.prod_right_ae] with s hs hm he hi
  have h₀ : absoluteKL (base N d) (density P v 0) ≠ ⊤ := by
    rw [density_initial]
    exact P.finite
  have hn : ∀ᵐ x ∂base N d, 0 ≤ density P v s x := by
    rw [density_positive_time _ _ hs.1]
    exact ae_of_all _ fun _ => v.nonneg _
  have hmass : (∫ x, density P v s x ∂base N d) = 1 := by
    rw [density_positive_time _ _ hs.1]
    exact hm
  have hw := L.fisher P h.finite hs.2
  rw [extendedDissipation_iff L.positive h.probability h₀ hs.2 hn hmass hw.measurable]
  refine ⟨?_, hw, h.kernel_inequality hs hm he⟩
  rw [← (absoluteKL_formula hn hmass).1, (entropy_formula hn hmass).1,
    density_positive_time _ _ hs.1]
  exact hi

end Estimates

namespace Evolution
variable {L}

theorem estimates (h : L.Evolution P T v) : L.Estimates P T v :=
  ⟨h.finite,h.gradient,h.mass,h.energy⟩

theorem probability (h : L.Evolution P T v) : ProbabilityData (density P v) T :=
  h.estimates.probability

theorem kernel_inequality (h : L.Evolution P T v) (hs : s ∈ Ioc 0 T)
    (hm : slice (base N d) v.p s = 1)
    (he : slice (base N d) v.H s +
      (∫ r in Ioc 0 s, slice (base N d) ((L.production N T).value v) r) ≤ P.S) :
    KernelDissipation (density P v) (L.vector v) L.f L.κ L.σ s :=
  h.estimates.kernel_inequality hs hm he

theorem dissipation (h : L.Evolution P T v) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ExtendedDissipation (density P v) (L.vector v) L.f L.κ L.σ s :=
  h.estimates.dissipation

end Evolution

end System

end JabinWang.Existence
