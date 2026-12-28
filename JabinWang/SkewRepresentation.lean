import JabinWang.SkewCurrent
import JabinWang.MultiplierAction

/-!
# Distributional equality of two skew velocities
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
  {t s T σ τ c B C R G h : ℝ} {p : Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

variable {A A' : Potential d} {D : Cell d → E} {φ ψ : SpaceTime N d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

/-- Equality is required only on periodic tests. The two matrices need
not have equal entries, even as almost everywhere classes. -/
def SameDrift (A A' : Potential d) : Prop :=
  ∀ j φ, PeriodicTest φ → potentialKernel A.coeff j φ = potentialKernel A'.coeff j φ

namespace Potential

def diff (A A' : Potential d) : Potential d where
  coeff j k x := A.coeff j k x - A'.coeff j k x
  measurable j k := (A.measurable j k).sub (A'.measurable j k)
  periodic j k a x := by simp only [A.periodic j k a x, A'.periodic j k a x]
  skew j k x := by rw [A.skew j k x, A'.skew j k x]; ring
  size := A.size + A'.size
  nonneg := add_nonneg A.nonneg A'.nonneg
  bound j k x := (abs_sub _ _).trans (add_le_add (A.bound j k x) (A'.bound j k x))

theorem diff_kernel (A A' : Potential d) (j : Fin d) {u : Cell d → ℝ} (hu : PeriodicTest u) :
    potentialKernel (A.diff A').coeff j u =
      potentialKernel A.coeff j u - potentialKernel A'.coeff j u := by
  have hi (M : Potential d) (k : Fin d) :=
    (hu.partial k).integrable_mul_right ((M.top j k).integrable (by simp))
  simp only [potentialKernel, diff, sub_mul, integral_sub (hi A _) (hi A' _),
    sum_sub_distrib, neg_sub]
  ring

end Potential

/-- A function representative of the row divergence of a skew potential. -/
structure Represents (A : Potential d) (D : Cell d → E) (e : Fin d → E) : Prop where
  measurable : StronglyMeasurable D
  periodic : ∀ a : Fin d → ℤ, Function.Periodic D (fun i => (a i : ℝ))
  integrable : Integrable D (torusVolume d)
  parts : ∀ j u, PeriodicTest u →
    (∫ x, ⟪D x,e j⟫ * u x ∂torusVolume d) = potentialKernel A.coeff j u

theorem SameDrift.zero (h : SameDrift A A') (e : Fin d → E) : Represents (A.diff A') 0 e := by
  refine ⟨stronglyMeasurable_const,fun _ _ => rfl,integrable_zero _ _ _,?_⟩
  intro j u hu
  rw [A.diff_kernel A' j hu,h j u hu,sub_self]
  simp

theorem Represents.divergence (h : Represents A D e) : BoundedDivergence D 0 e := by
  refine ⟨h.measurable,h.periodic,measurable_const,fun _ _ => rfl,MemLp.zero,?_⟩
  intro u hu
  have hi (j : Fin d) (_ : j ∈ univ) :=
    (hu.partial j).integrable_mul_right (h.integrable.inner_const (e j))
  refine ⟨integrable_finset_sum univ hi,?_⟩
  rw [integral_finset_sum univ hi]
  simp only [h.parts _ _ (hu.partial _),Pi.zero_apply,zero_mul,integral_zero]
  exact (A.divergenceFree u hu).symm

end Skew

end

end JabinWang
