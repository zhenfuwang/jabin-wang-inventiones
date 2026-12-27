import Checks.LabelMode
import JabinWang.Proposition1Ten
import JabinWang.SmoothPair

/-!
# The unit test in (10) measures the chosen Fourier mode
-/

namespace JabinWang
namespace Checks.Labels
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

theorem unit_test : PairSobolev (fun _ (_ : Fin 2 → Cell 2) => 1)
    (fun _ _ _ => 0) (fun _ => 1) 1 := by
  have ht : JointPeriodicTest (fun _ : Fin 2 → Cell 2 => (1 : ℝ)) :=
    joint_of_periodic contDiff_const (fun _ _ => rfl)
  simpa [jointPartial] using ht.pair_sobolev (fun _ => by norm_num)
    (fun _ => by simp [jointPartial]) (t := 1) (c := fun _ => 1) measurable_const
    (integrable_const (μ := volume.restrict (Ioc (0 : ℝ) 1)) _) (by simp)

theorem mode_integrable (a : Fin 2 ↪ Fin N) (μ : Measure (ℝ × (Fin N → Cell 2))) [IsFiniteMeasure μ] :
    Integrable (fun z => mode a z.2) μ :=
  Integrable.mono' (integrable_const 1)
    ((mode_test a).1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => (norm_eq_abs _).trans_le (mode_abs a z.2))

theorem norm_lower {a : Fin 2 ↪ Fin N} {μ : Measure (ℝ × (Fin N → Cell 2))} [IsFiniteMeasure μ]
    {ν : Measure (ℝ × (Fin 2 → Cell 2))} (hp : MeasurePreserving (projectLabels a) μ ν)
    (ht : PairProduct ν (fun _ _ => 1) kernel) :
    2 * π * (∫ z, mode a z.2 ∂μ) ≤ pairKernelNorm ν (fun _ _ => 1) kernel := by
  let g := pairObservable (fun _ _ => 1) speed
  have hk : KernelDensity kernel 0 speed :=
    ⟨speed_test.1.continuous.measurable,speed_test.2,speed_test.integrable,fun _ _ => rfl⟩
  have hm : Measurable g := measurable_pairObservable measurable_const hk.measurable
  have he : g ∘ projectLabels a = fun z => 2 * π * mode a z.2 := by
    funext z
    simp [g,projectLabels,pairObservable,speed,mode]
  have hi : Integrable g ν := by
    apply (hp.integrable_comp hm.aestronglyMeasurable).mp
    rw [he]
    exact (mode_integrable a μ).const_mul _
  have hval : pairKernelAction ν (fun _ _ => 1) kernel 0 = 2 * π * (∫ z, mode a z.2 ∂μ) := by
    rw [ht.ordinary 0 speed hk hi]
    change (∫ y, g y ∂ν) = _
    rw [← hp.map_eq,integral_map_of_stronglyMeasurable hp.measurable hm.stronglyMeasurable]
    simpa only [Function.comp_def] using
      (congrArg (fun f => ∫ z, f z ∂μ) he).trans (integral_const_mul _ _)
  rw [← hval,pairKernelNorm,Fin.sum_univ_two]
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).ge.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))))

end Checks.Labels

end JabinWang
