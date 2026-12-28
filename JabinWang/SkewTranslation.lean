import JabinWang.SkewRepresentation

/-!
# Adding a bounded skew matrix to a drift potential
-/

namespace JabinWang

open MeasureTheory Filter Inviscid
open Set (Icc Ioc Ico Ioo)
open Finset
open Existence (Config SpaceTime base region dx dx_moving moving_top)
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G : ℝ} {p : Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A A' : Potential d} {D : Cell d → E} {φ ψ : SpaceTime N d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

namespace Potential

def add (A M : Potential d) : Potential d where
  coeff j k x := A.coeff j k x + M.coeff j k x
  measurable j k := (A.measurable j k).add (M.measurable j k)
  periodic j k a := (A.periodic j k a).add (M.periodic j k a)
  skew j k x := by rw [A.skew j k x,M.skew j k x,neg_add]
  size := A.size + M.size
  nonneg := add_nonneg A.nonneg M.nonneg
  bound j k x := (abs_add_le _ _).trans (add_le_add (A.bound j k x) (M.bound j k x))

theorem add_kernel (A M : Potential d) (j : Fin d) {u : Cell d → ℝ} (hu : PeriodicTest u) :
    potentialKernel (A.add M).coeff j u =
      potentialKernel A.coeff j u + potentialKernel M.coeff j u := by
  have hi (P : Potential d) (k : Fin d) :=
    (hu.partial k).integrable_mul_right ((P.top j k).integrable (by simp))
  simp only [potentialKernel,add,add_mul,integral_add (hi A _) (hi M _),
    sum_add_distrib,neg_add]

/-- Constant matrices change neither the drift nor its action on a
density with only weak spatial derivatives. -/
theorem translate (A M : Potential d) (hm : ∀ j k x, M.coeff j k x = M.coeff j k 0) :
    SameDrift (A.add M) A := by
  intro j u hu
  rw [A.add_kernel M j hu]
  have hz : potentialKernel M.coeff j u = 0 := by
    unfold potentialKernel
    have he (k) : (∫ x, M.coeff j k x * cellPartial k u x ∂torusVolume d) = 0 := by
      rw [show M.coeff j k = fun _ => M.coeff j k 0 from funext (hm j k)]
      rw [integral_const_mul,hu.integral_partial,mul_zero]
    simp only [he,sum_const_zero,neg_zero]
  rw [hz,add_zero]

end Potential

theorem Represents.add (h : Represents A D e) (M : Potential d) :
    Represents ((M.add A).diff M) D e := by
  refine ⟨h.measurable,h.periodic,h.integrable,?_⟩
  intro j u hu
  rw [h.parts j u hu,(M.add A).diff_kernel M j hu,M.add_kernel A j hu,add_sub_cancel_left]

end Skew

end

end JabinWang
