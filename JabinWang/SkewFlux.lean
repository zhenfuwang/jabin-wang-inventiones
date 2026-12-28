import JabinWang.SkewPotential
import JabinWang.InviscidHeatBalance
import JabinWang.InviscidWeakLog

/-!
# A bounded skew potential in the external drift
-/

namespace JabinWang

open MeasureTheory Filter Set Inviscid
open scoped RealInnerProductSpace ENNReal Topology

noncomputable section

namespace Skew

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q ρ : ℝ → (Fin N → Cell d) → ℝ} {r v : ℝ → Cell d → ℝ}
  {w : Fin N → ℝ × (Fin N → Cell d) → E} {e : Fin d → E}
  {F : Cell d → E} {f : Cell d → ℝ} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ}
  {t s T σ τ c B C R G h : ℝ} {p a b : ℝ × Cell d → ℝ}
  {g : ℝ → Fin d → Cell d → ℝ} {u : ℕ → ℝ → Fin d → Cell d → ℝ}

/-- The added drift is the row divergence of this matrix in distributions. -/
structure Potential (d : ℕ) where
  coeff : Fin d → Fin d → Cell d → ℝ
  measurable : ∀ j k, Measurable (coeff j k)
  periodic : ∀ j k (z : Fin d → ℤ), Function.Periodic (coeff j k) (fun i => (z i : ℝ))
  skew : ∀ j k x, coeff j k x = -coeff k j x
  size : ℝ
  nonneg : 0 ≤ size
  bound : ∀ j k x, |coeff j k x| ≤ size

instance : Zero (Potential d) :=
  ⟨⟨0,fun _ _ => measurable_const,fun _ _ _ _ => rfl,by simp,0,le_rfl,by simp⟩⟩

namespace Potential

variable (A : Potential d)

theorem divergenceFree : DivergenceFreeKernel (potentialKernel A.coeff) :=
  IsPotential.divergenceFree (V := A.coeff) (fun _ _ _ => rfl)
    (fun j k => ae_of_all _ (A.skew j k))

def act (σ : ℝ) (v : Fin d → Cell d → ℝ) (j : Fin d) (x : Cell d) :=
  σ * v j x + ∑ k, A.coeff j k x * v k x

def flux (σ : ℝ) (g : ℝ → Fin d → Cell d → ℝ) (s : ℝ) := A.act σ (g s)

def limitBound (σ C : ℝ) := |σ| * C + d * (A.size * C)

theorem act_bound_at {v : Fin d → Cell d → ℝ} (σ : ℝ) (j : Fin d) (x : Cell d)
    (hv : ∀ k, |v k x| ≤ C) : |A.act σ v j x| ≤ A.limitBound σ C := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (k : Fin d) : |A.coeff j k x * v k x| ≤ A.size * C := by
    rw [abs_mul]
    exact mul_le_mul (A.bound _ _ _) (hv _) (abs_nonneg _) A.nonneg
  simpa using Finset.sum_le_sum (s := Finset.univ) fun k _ => hb k

theorem act_bound {v : Fin d → Cell d → ℝ} (hv : ∀ j x, |v j x| ≤ C)
    (σ : ℝ) (j : Fin d) (x : Cell d) : |A.act σ v j x| ≤ A.limitBound σ C :=
  A.act_bound_at σ j x (fun k => hv k x)

theorem act_measurable {v : Fin d → Cell d → ℝ} (hv : ∀ j, Measurable (v j))
    (σ : ℝ) (j : Fin d) : Measurable (A.act σ v j) :=
  (measurable_const.mul (hv j)).add
    (Finset.measurable_sum _ fun k _ => (A.measurable j k).mul (hv k))

theorem transpose (x : Cell d) (y z : Fin d → ℝ) :
    (∑ j, (∑ k, A.coeff j k x * y k) * z j) =
      -(∑ j, (∑ k, A.coeff j k x * z k) * y j) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [A.skew k j]
  ring

theorem work (σ : ℝ) (v : Fin d → Cell d → ℝ) (x : Cell d) :
    (∑ j, A.act σ v j x * v j x) = σ * ∑ j, (v j x)^2 := by
  have hz := A.transpose x (fun j => v j x) (fun j => v j x)
  simp only [act,add_mul,Finset.sum_add_distrib,mul_assoc,sq,Finset.mul_sum]
  linarith only [hz]

theorem quotient (σ : ℝ) (v : Fin d → Cell d → ℝ) (l : Cell d → ℝ)
    (j : Fin d) (x : Cell d) :
    A.act σ (fun k y => v k y / l y) j x = A.act σ v j x / l x := by
  simp only [act,add_div,Finset.sum_div,mul_div_assoc]

end Potential

end Skew

end

end JabinWang
