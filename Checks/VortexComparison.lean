import Checks.VortexBalance

/-!
# Theorem 2 with a nonsmooth score and a singular vortex

Neither the reference nor the velocity satisfies the pointwise smooth
hypotheses of the classical comparison. The particle solution uses the
transposed interaction on all joint tests.
-/

namespace JabinWang.Checks.VortexWave
open MeasureTheory Set Real Inviscid VortexHeat

theorem comparison {t : ℝ} (ht : 0 < t) :
    (¬ DifferentiableAt ℝ (cellPartial 1 (fun x => log (profile x))) 0) ∧
    (∀ j, ¬ MemLp (exceptional j) 2 (torusVolume 2)) ∧
    ∃ U : ℝ, 0 < U ∧ ∀ N : ℕ, 0 < N →
      LinearEstimate (N := N) (fun _ _ => 1) (fun _ => profile) U 1 0 0 t := by
  refine ⟨log_corner, ?_, ?_⟩
  · intro j hj
    have hi := hj.ae_eq (ae_restrict_of_ae (exceptional_ae j).symm)
    exact (Vortex.cutoff_correction 1).not_memLp one_ne_zero j le_rfl hi
  obtain ⟨B,hr⟩ := reference t
  obtain ⟨J,hJ,hlog⟩ := log_lip.slice
  obtain ⟨M,hM,hs⟩ := hessian
  have he := functionFlux_congr (equation ht.le) exceptional_ae
  have hu := theorem2 (EuclideanSpace.basisFun (Fin 2) ℝ) (by decide) ht le_rfl hJ hM
    (zero_field _) exceptional_kernel hr he (ae_of_all _ fun _ => hlog)
    (ae_of_all _ fun _ => hs)
  have hV : 0 ≤ divergenceSize (0 : Cell 2 → ℝ) := ENNReal.toReal_nonneg
  refine ⟨_, theorem2Constant_pos 2 hJ hM hV le_rfl ht.le B, ?_⟩
  intro N hN
  simpa only [add_zero] using hu N hN 0 le_rfl _ _ (exceptional_particle N ht)

end JabinWang.Checks.VortexWave
