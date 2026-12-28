import Checks.StripCollision
import Checks.LacunaryFlux
import JabinWang.SkewReferenceTangent

/-!
# A distributional external field supported by two interfaces
-/

namespace JabinWang

namespace Checks.SkewStrip

open MeasureTheory Filter Set Inviscid Skew StripCollision
open scoped ENNReal RealInnerProductSpace

noncomputable section

def step (x : Cell 2) : ℝ := if Int.fract (x 1) ≤ 1/2 then 1 else 0

theorem step_measurable : Measurable step :=
  Measurable.ite (measurableSet_le (measurable_pi_apply 1).fract measurable_const)
    measurable_const measurable_const

theorem step_bound (x : Cell 2) : |step x| ≤ 1 := by
  unfold step
  split <;> simp

def strip : Potential 2 where
  coeff := hamiltonianMatrix (n := 1) step
  measurable := fun _ _ => measurable_const.mul step_measurable
  periodic := by
    intro j k z x
    simp only [hamiltonianMatrix,step,Pi.add_apply,Int.fract_add_intCast]
  skew := by
    intro j k x
    rw [hamiltonianMatrix,hamiltonianMatrix,symplectic_skew (n := 1) j k,neg_mul]
  size := 1
  nonneg := zero_le_one
  bound := by
    intro j k x
    rw [hamiltonianMatrix,abs_mul]
    exact mul_le_one₀ (symplectic_bound (n := 1) j k) (abs_nonneg _) (step_bound x)

theorem distribution : potentialKernel strip.coeff = K := by
  rw [hamiltonian]
  have he : step =ᵐ[torusVolume 2] H := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin 2 =>
      (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1)))] with x hx
    simp [step,H,level,stripLevel,Set.indicator,Int.fract_eq_self.mpr (hx 1 trivial)]
  funext j φ
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => integral_congr_ae ?_)
  filter_upwards [he] with x hx
  simp only [strip,hamiltonianMatrix,hx]

theorem singular :
    ¬ ∃ v : Cell 2 → ℝ, Integrable v (torusVolume 2) ∧
      ∀ φ, PeriodicTest φ → potentialKernel strip.coeff 0 φ = ∫ x, v x * φ x ∂torusVolume 2 := by
  rw [distribution]
  exact no_density

def Vertical (u : Cell 2 → ℝ) := ∀ x y : Cell 2, x 1 = y 1 → u x = u y

theorem Vertical.derivative {u : Cell 2 → ℝ} (hu : Vertical u) (j : Fin 2) :
    Vertical (cellPartial j u) := by
  intro x y h
  have he : (fun z => u (z + (y-x))) = u := by
    funext z
    exact hu _ _ (by simp [h])
  rw [cellPartial,cellPartial,show y = x + (y-x) from by abel,← fderiv_comp_add_right,he]

theorem Vertical.flat {u : Cell 2 → ℝ} (hu : Vertical u) : cellPartial 0 u = 0 := by
  funext x
  unfold cellPartial
  by_cases h : DifferentiableAt ℝ u x
  · let v : Cell 2 := Pi.single 0 1
    have he : (fun a : ℝ => u (x + a • v)) = fun _ => u x :=
      funext fun a => hu _ _ (by simp [v])
    have ht : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have hd : HasDerivAt (fun a : ℝ => u (x + a • v)) (fderiv ℝ u x v) 0 := by
      have hx : DifferentiableAt ℝ u (x + (0:ℝ) • v) := by simpa using h
      simpa using hx.hasFDerivAt.comp_hasDerivAt 0 ht
    rw [he] at hd
    exact hd.unique (hasDerivAt_const _ _)
  rw [fderiv_zero_of_not_differentiableAt h]
  rfl

end

end Checks.SkewStrip

end JabinWang
