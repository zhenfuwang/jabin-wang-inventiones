import JabinWang.DivergenceFreeKernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Distributional divergence of skew matrix potentials

A bounded matrix given only on the unit cell defines a periodic
distribution by testing. A representative on the cover can be recovered
from fractional parts. Skew symmetry cancels the Hessian of every test
even for potentials with jumps.
-/

namespace JabinWang
open MeasureTheory Set Finset Filter
open scoped ContDiff ENNReal

variable {d : ℕ} {ι : Type*} {f : Cell d → ℝ} {κ : KernelDistribution d} {B : ℝ}
  {V : Fin d → Fin d → Cell d → ℝ}

theorem cell_linf_bound {d : ℕ} {f : Cell d → ℝ} (h : MemLp f ∞ (torusVolume d)) :
    ∀ᵐ x ∂torusVolume d, |f x| ≤ (eLpNorm f ∞ (torusVolume d)).toReal := by
  have hb : ∀ᵐ x ∂torusVolume d, ‖f x‖ₑ ≤ eLpNorm f ∞ (torusVolume d) := by
    rw [eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  filter_upwards [hb] with x hx
  simpa only [toReal_enorm', Real.norm_eq_abs] using ENNReal.toReal_mono h.2.ne hx

theorem cell_periodic_version (h : AEMeasurable f (torusVolume d)) :
    ∃ g, Measurable g ∧ (∀ b : Fin d → ℤ, Function.Periodic g (fun j => (b j : ℝ))) ∧
      g =ᵐ[torusVolume d] f := by
  let p := fun x : Cell d => fun j => Int.fract (x j)
  have hp : Measurable p := measurable_pi_lambda _ fun j => (measurable_pi_apply j).fract
  refine ⟨h.mk f ∘ p, h.measurable_mk.comp hp, fun b x => congrArg (h.mk f) ?_, ?_⟩
  · exact funext fun j => Int.fract_add_intCast (x j) (b j)
  · refine EventuallyEq.trans ?_ h.ae_eq_mk.symm
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin d =>
      (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) 1)))] with x hx
    exact congrArg (h.mk f) (show p x = x from funext fun j => Int.fract_eq_self.mpr (hx j trivial))

/-- Cell representatives need no periodicity or pointwise bounds. -/
theorem IsPotential.size_of_ae {A : CellAction d ι} {U : ι → Fin d → Cell d → ℝ}
    (h : IsPotential A U) (hB : 0 ≤ B)
    (hm : ∀ i j, AEMeasurable (U i j) (torusVolume d))
    (hb : ∀ i j, ∀ᵐ x ∂torusVolume d, |U i j x| ≤ B) : PotentialSize A B := by
  choose W hW hp hw using fun i j => cell_periodic_version (hm i j)
  refine ⟨hB, W, ?_, fun i j => ⟨hW i j, hp i j, ?_⟩⟩
  · intro i φ hφ
    rw [h i φ hφ]
    exact congrArg Neg.neg (sum_congr rfl fun j _ =>
      integral_congr_ae ((hw i j).symm.mul (ae_eq_refl _)))
  · filter_upwards [hw i j, hb i j] with x hx he
    exact hx.symm ▸ he

theorem PeriodicTest.mixed_partial {φ : Cell d → ℝ} (h : PeriodicTest φ) (i j : Fin d) :
    cellPartial j (cellPartial i φ) = cellPartial i (cellPartial j φ) := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (h.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he (l m : Fin d) :
      cellPartial m (cellPartial l φ) x =
        fderiv ℝ (fderiv ℝ φ) x (Pi.single m 1) (Pi.single l 1) := by
    unfold cellPartial
    rw [fderiv_clm_apply hd (differentiableAt_const (Pi.single l 1))]
    simp
  rw [he, he]
  exact (h.1.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq _ _

/-- The skew condition is only imposed almost everywhere and may
have a different exceptional set for each pair of indices. -/
def SkewOnCell (V : Fin d → Fin d → Cell d → ℝ) : Prop :=
  ∀ i j, ∀ᵐ x ∂torusVolume d, V i j x = -V j i x

theorem IsPotential.divergenceFree (h : IsPotential κ V) (ha : SkewOnCell V) :
    DivergenceFreeKernel κ := by
  intro φ hφ
  let A (i j : Fin d) := ∫ x, V i j x * cellPartial j (cellPartial i φ) x ∂torusVolume d
  have he (i j : Fin d) : A i j = -A j i := by
    unfold A
    rw [← integral_neg, hφ.mixed_partial i j]
    apply integral_congr_ae
    filter_upwards [ha i j] with x hx
    rw [hx, neg_mul]
  have hz : (∑ i, ∑ j, A i j) = -(∑ i, ∑ j, A i j) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => he j i
  simp only [kernelDiv, h _ _ (hφ.partial _), ← sum_neg_distrib, neg_neg]
  change (∑ i, ∑ j, A i j) = 0
  linarith

/-- Row divergence on the torus, in the sign convention of Definition 1. -/
noncomputable def potentialKernel (V : Fin d → Fin d → Cell d → ℝ) : KernelDistribution d :=
  fun i φ => -(∑ j, ∫ x, V i j x * cellPartial j φ x ∂torusVolume d)

theorem potentialKernel_isPotential (V : Fin d → Fin d → Cell d → ℝ) :
    IsPotential (potentialKernel V) V := fun _ _ _ => rfl

end JabinWang
