import JabinWang.PairKernel
import JabinWang.LabelProjection
import JabinWang.CellShift

/-!
# Recovering the kernel from the uniform marginal

A separable test of the relative position reduces the integral on
the uniform marginal to the distribution acting on one periodic test.
-/

namespace JabinWang
open MeasureTheory Set Filter

variable {d N : ℕ} {κ : KernelDistribution d} {g : Cell d → ℝ}

theorem PeriodicTest.integral_relative (hg : PeriodicTest g) :
    (∫ x : Fin 2 → Cell d, g (x 0 - x 1) ∂Measure.pi fun _ => torusVolume d) =
      ∫ x, g x ∂torusVolume d := by
  let m := torusVolume d
  have hp := (measurePreserving_finTwoArrow m).symm MeasurableEquiv.finTwoArrow
  have hi : Integrable (fun z : Cell d × Cell d => g (z.1 - z.2)) (m.prod m) := by
    obtain ⟨B, hb⟩ := hg.bounded
    exact Integrable.of_bound (hg.1.continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable B (ae_of_all _ fun _ => hb _)
  rw [← hp.integral_comp' (fun x => g (x 0 - x 1))]
  change (∫ z, g (z.1 - z.2) ∂m.prod m) = _
  rw [integral_prod _ hi]
  simp only [m, integral_cell_sub hg.2]
  simp

theorem marginalLaw_one (d : ℕ) (s : ℝ) {k : ℕ} (a : Fin k ↪ Fin N) :
    marginalLaw (fun (_ : ℝ) (_ : Fin N → Cell d) => 1) s a =
      (volume.restrict (Ioc 0 s)).prod (Measure.pi fun _ : Fin k => torusVolume d) := by
  simp [marginalLaw, marginalFlow, marginalDensity, particleLaw, withDensity_const]

theorem pairObservable_uniform (a : Fin 2 ↪ Fin N) (s : ℝ) (hg : PeriodicTest g)
    {f : Cell d → ℝ} (hf : PeriodicTest f) {c : ℝ → ℝ} (hi : IntegrableOn c (Ioc 0 s)) :
    let p := fun (_ : ℝ) (_ : Fin N → Cell d) => (1 : ℝ)
    let Q := pairObservable (fun u x => c u * g (x 0 - x 1)) f
    Integrable Q (marginalLaw p s a) ∧ (∫ y, Q y ∂marginalLaw p s a) =
      (∫ u in Ioc 0 s, c u) * ∫ x, f x * g x ∂torusVolume d := by
  have hfg : PeriodicTest (fun x => f x * g x) :=
    ⟨hf.1.mul hg.1, fun b x => congrArg₂ (· * ·) (hf.2 b x) (hg.2 b x)⟩
  have he : pairObservable (fun u x => c u * g (x 0 - x 1)) f =
      fun z => c z.1 * (f (z.2 0 - z.2 1) * g (z.2 0 - z.2 1)) :=
    funext fun z => by unfold pairObservable; ring
  dsimp only
  rw [he, marginalLaw_one, integral_prod_mul c
    (fun x : Fin 2 → Cell d => f (x 0 - x 1) * g (x 0 - x 1)), hfg.integral_relative]
  refine ⟨Integrable.mul_prod (g := fun x : Fin 2 → Cell d => f (x 0 - x 1) * g (x 0 - x 1)) hi ?_, rfl⟩
  obtain ⟨B, hb⟩ := hfg.bounded
  exact Integrable.of_bound (hfg.1.continuous.comp
    (show Continuous (fun x : Fin 2 → Cell d => x 0 - x 1) by fun_prop)).aestronglyMeasurable
    B (ae_of_all _ fun _ => hb _)

theorem pairKernelAction_uniform (a : Fin 2 ↪ Fin N) (s : ℝ) (hg : PeriodicTest g)
    (hk : NegSobolev κ) (hd : NegSobolev (kernelDiv κ)) (i : Fin d) {c : ℝ → ℝ}
    (hi : IntegrableOn c (Ioc 0 s)) :
    let p := fun (_ : ℝ) (_ : Fin N → Cell d) => (1 : ℝ)
    pairKernelAction (marginalLaw p s a) (fun u x => c u * g (x 0 - x 1)) κ i =
      (∫ u in Ioc 0 s, c u) * κ i g := by
  intro p
  have ha := regularizedKernel_approximation hk hd
  apply Tendsto.limUnder_eq
  refine ((ha.convergence.tests i g hg).const_mul (∫ u in Ioc 0 s, c u)).congr'
    (Eventually.of_forall fun n => ?_)
  exact (pairObservable_uniform a s hg (ha.smooth n i) hi).2.symm

end JabinWang
