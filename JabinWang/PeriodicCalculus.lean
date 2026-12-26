import JabinWang.PeriodicTest
import JabinWang.CellShift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculus of periodic tests

Periodicity gives zero cell mean for each test derivative. In particular
one may subtract the mean of a vector potential without changing its
distributional divergence.
-/

namespace JabinWang
open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {φ : Cell d → ℝ}

theorem PeriodicTest.partial (h : PeriodicTest φ) (i : Fin d) :
    PeriodicTest (cellPartial i φ) := by
  refine ⟨(h.1.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  intro b x
  unfold cellPartial
  rw [← fderiv_comp_add_right, show (fun y => φ (y + fun i => (b i : ℝ))) = φ from funext (h.2 b)]

theorem PeriodicTest.shift (h : PeriodicTest φ) (a : Cell d) :
    PeriodicTest (fun x => φ (x + a)) := by
  refine ⟨h.1.comp (contDiff_id.add contDiff_const), fun b x => ?_⟩
  dsimp only
  rw [add_right_comm, h.2 b]

theorem cellPartial_shift (a : Cell d) (j : Fin d) :
    cellPartial j (fun x => φ (x + a)) = fun x => cellPartial j φ (x + a) := by
  funext x
  rw [cellPartial, fderiv_comp_add_right, cellPartial]

theorem PeriodicTest.bounded (h : PeriodicTest φ) :
    ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Cell d)) (b := 1)).exists_bound_of_continuousOn
    h.1.continuous.continuousOn
  refine ⟨C, fun x => ?_⟩
  let y := fun j => Int.fract (x j)
  have hy : y ∈ Icc (0 : Cell d) 1 :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  have hx : y + (fun j => (⌊x j⌋ : ℝ)) = x := by
    funext j
    simp only [y, Pi.add_apply, Int.fract, sub_add_cancel]
  have he := h.2 (fun j => ⌊x j⌋) y
  rw [hx] at he
  rw [he]
  exact hC _ hy

theorem PeriodicTest.integrable (h : PeriodicTest φ) : Integrable φ (torusVolume d) := by
  obtain ⟨C, hC⟩ := h.bounded
  exact Integrable.of_bound h.1.continuous.aestronglyMeasurable C (ae_of_all _ hC)

theorem PeriodicTest.integral_partial (h : PeriodicTest φ) (j : Fin d) :
    (∫ x, cellPartial j φ x ∂torusVolume d) = 0 := by
  let v : Cell d := Pi.single j 1
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let F := fun t : ℝ => fun x : Cell d => cellPartial j φ (x + t • v)
  have hc := (h.partial j).1.continuous
  have hF : Continuous (Function.uncurry F) :=
    hc.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  obtain ⟨C, hC⟩ := (h.partial j).bounded
  have hi : Integrable (Function.uncurry F) (μ.prod (torusVolume d)) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun _ => hC _)
  have he (x) : (∫ t, F t x ∂μ) = 0 := by
    have hd (t : ℝ) : HasDerivAt (fun a : ℝ => φ (x + a • v)) (F t x) t := by
      have hl : HasDerivAt (fun a : ℝ => x + a • v) v t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
      exact ((h.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl)
    have hf : Continuous (fun t => F t x) := hF.comp (continuous_id.prodMk continuous_const)
    have hv : φ (x + v) = φ x := by
      have hv' : v = fun i => (((Pi.single j 1 : Fin d → ℤ) i) : ℝ) := by
        ext i
        simp [v, Pi.single_apply, apply_ite]
      rw [hv', h.2 _ x]
    unfold μ
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hf.intervalIntegrable _ _)]
    simp only [zero_smul, one_smul, add_zero, hv, sub_self]
  have hshift (t : ℝ) : (∫ x, F t x ∂torusVolume d) = ∫ x, cellPartial j φ x ∂torusVolume d :=
    integral_cell_shift (h.partial j).2 (t • v)
  have hs := integral_integral_swap hi
  simp_rw [hshift, he] at hs
  simpa using hs

end JabinWang
