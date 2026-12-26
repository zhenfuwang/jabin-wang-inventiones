import JabinWang.PeriodicSmoothing
import JabinWang.TorusMeasure
import Mathlib.MeasureTheory.Function.Floor

/-!
# Smooth periodic tests for the entropy dual formula

Extend a bounded measurable test from the product of the half-open unit
cells to the whole configuration space by taking fractional parts. Smoothing
this lift preserves the bound and every integer period. The resulting tests
converge almost everywhere for the product of the torus measures.
-/

namespace JabinWang
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {N d : ℕ}

/-- A smooth bounded test on the configuration space of all particles,
periodic in each coordinate of each particle. -/
def JointPeriodicTest (φ : (Fin N → Cell d) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧
    (∀ a : Fin N → Fin d → ℤ, Function.Periodic φ (fun i j => (a i j : ℝ))) ∧
    ∃ C : ℝ, ∀ x, |φ x| ≤ C

/-- The representative in the half-open unit cell for every particle. -/
noncomputable def fracCoords (x : Fin N → Cell d) : Fin N → Cell d :=
  fun i j => Int.fract (x i j)

theorem measurable_fracCoords : Measurable (fracCoords (N := N) (d := d)) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    ((measurable_pi_apply j).comp (measurable_pi_apply i)).fract

theorem fracCoords_periodic (a : Fin N → Fin d → ℤ) :
    Function.Periodic fracCoords (fun i j => (a i j : ℝ)) := by
  intro x
  funext i j
  exact Int.fract_add_intCast (x i j) (a i j)

/-- Smooth periodic approximation on the joint torus, with one uniform
bound for every particle configuration and smoothing scale. -/
theorem exists_jointPeriodicTest_seq {φ : (Fin N → Cell d) → ℝ}
    (hφ : Measurable φ) (hB : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∃ ψ : ℕ → (Fin N → Cell d) → ℝ, (∀ n, JointPeriodicTest (ψ n)) ∧
      (∃ C : ℝ, ∀ n x, |ψ n x| ≤ C) ∧
      ∀ᵐ x ∂Measure.pi (fun _ : Fin N => torusVolume d),
        Tendsto (fun n => ψ n x) atTop (𝓝 (φ x)) := by
  letI : (volume : Measure (Fin N → Cell d)).IsAddHaarMeasure := .mk
  obtain ⟨C, hC⟩ := hB
  let f := φ ∘ fracCoords
  have hm : Measurable f := hφ.comp measurable_fracCoords
  have hb (x) : ‖f x‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact hC _
  have hf : LocallyIntegrable f volume := by
    have hi : LocallyIntegrable (fun _ : Fin N → Cell d => C) volume :=
      continuous_const.locallyIntegrable
    exact hi.mono hm.aestronglyMeasurable (ae_of_all _ fun x =>
      (hb x).trans (le_abs_self C))
  have hbound (n x) : |smoothSeq volume f n x| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact smoothSeq_bound hb n x
  refine ⟨smoothSeq volume f, fun n => ⟨smoothSeq_smooth hf n, ?_, C, hbound n⟩,
    ⟨C, hbound⟩, ?_⟩
  · intro a
    apply smoothSeq_periodic
    intro x
    exact congrArg φ (fracCoords_periodic a x)
  · let S : Set (Cell d) := univ.pi (fun _ => Ico (0 : ℝ) 1)
    have hs : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have he : Measure.pi (fun _ : Fin N => torusVolume d) =
        volume.restrict (univ.pi fun _ : Fin N => S) :=
      (Measure.restrict_pi_pi (fun _ : Fin N => (volume : Measure (Cell d))) (fun _ => S)).symm
    rw [he]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => hs),
      ae_restrict_of_ae (smoothSeq_ae hf)] with x hx hlim
    have hrep : fracCoords x = x := by
      funext i j
      exact Int.fract_eq_self.mpr (hx i trivial j trivial)
    simpa only [f, Function.comp_apply, hrep] using hlim

end JabinWang
