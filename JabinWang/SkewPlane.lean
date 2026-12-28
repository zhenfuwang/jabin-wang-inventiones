import JabinWang.SkewRepresentation

/-!
# A skew potential in a coordinate plane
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
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℝ → ℝ} {i j : Fin d}

variable {A A' : Potential d} {D : Cell d → E} {ψ : Cell d → ℝ} {V : Fin d → Cell d → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Cell d} {b : Ω → ℝ}
  {y H : Fin d → Ω → ℝ} {J : Fin d → Fin d → Ω → ℝ}

/-- Put a scalar coefficient and its negative in transposed entries. -/
def plane (i j : Fin d) (p : Cell d → ℝ) (k l : Fin d) (x : Cell d) : ℝ :=
  (if k = i ∧ l = j then p x else 0) - (if l = i ∧ k = j then p x else 0)

theorem plane_skew (i j : Fin d) (p : Cell d → ℝ) : SkewOnCell (plane i j p) :=
  fun _ _ => ae_of_all _ fun _ => by simp only [plane,neg_sub]

theorem plane_top (i j : Fin d) (hp : MemLp p ∞ (torusVolume d)) (k l : Fin d) :
    MemLp (plane i j p k l) ∞ (torusVolume d) := by
  have he (a b : Fin d) :
      MemLp (fun x => if a = i ∧ b = j then p x else 0) ∞ (torusVolume d) := by
    by_cases h : a = i ∧ b = j
    · simpa only [if_pos h] using hp
    simp only [if_neg h]
    exact MemLp.zero
  exact (he k l).sub (he l k)

theorem plane_bound (i j k l : Fin d) (p : Cell d → ℝ) (x : Cell d) :
    |plane i j p k l x| ≤ |p x| := by
  unfold plane
  split <;> split <;> simp [abs_nonneg]

theorem plane_kernel (hij : i ≠ j) (p ψ : Cell d → ℝ) (k : Fin d) :
    potentialKernel (plane i j p) k ψ =
      if k = i then -(∫ x, p x * cellPartial j ψ x ∂torusVolume d)
      else if k = j then ∫ x, p x * cellPartial i ψ x ∂torusVolume d else 0 := by
  unfold potentialKernel
  by_cases hi : k = i
  · subst k
    rw [if_pos rfl,sum_eq_single j]
    · simp [plane,hij]
    · intro b _ hb
      simp [plane,hij,hb]
    simp
  by_cases hj : k = j
  · subst k
    rw [if_neg hi,if_pos rfl,sum_eq_single i]
    · simp [plane,hi,integral_neg]
    · intro b _ hb
      simp [plane,hi,hb]
    simp
  simp [plane,hi,hj]

end Skew

end

end JabinWang
