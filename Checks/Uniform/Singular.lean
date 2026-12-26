import Checks.Uniform.Interaction
import Checks.Uniform.Law
import JabinWang.Theorem1Closed

/-!
# Definition 2 for a solenoidal distribution

The constant law is an entropy solution for every solenoidal kernel
in the negative Sobolev space of Definition 1. Integrability of the
external field on a cell follows from its distributional divergence
identity and the basis expansion.
-/

namespace JabinWang.Checks
open MeasureTheory

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cell d → E} {κ : KernelDistribution d} {t σN : ℝ}

theorem uniform_solenoidal (N : ℕ) (ht : 0 ≤ t) (σN : ℝ)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ)
    (hF : BoundedDivergence F 0 e) :
    SpaceTimeEntropySolution (N := N) (fun _ _ => 1) 0 e F 0 κ σN t := by
  have hn := norm_le_sum_abs_inner_of_expansion e.orthonormal (fun v => by
    simpa only [real_inner_comm v] using (e.sum_repr' v).symm)
  have hi : Integrable F (torusVolume d) :=
    (integrable_norm_iff hF.measurable.aestronglyMeasurable).mp
      (hF.distributional.tests.integrable_norm measurable_id hF.measurable hn)
  have h := uniform_entropy_solution N ht σN hF hi
  refine ⟨⟨h.measurable, h.nonneg, h.mass, h.initial, h.entropy, h.gradient, h.fisher,
    h.current, ?_⟩, ?_⟩
  · filter_upwards with s
    simp [KernelDissipation, logPairing, liftSum, hd.particle_divergence]
  · intro φ hφ hp
    have hs (s : ℝ) : JointPeriodicTest (fun x => φ (s, x)) :=
      joint_of_periodic (hφ.comp (contDiff_const.prodMk contDiff_id)) (hp s)
    simpa only [fun s => uniform_singular_drift hd hk e.orthonormal hF hi (hs s) s,
      fun s => uniform_drift hF hi (hs s) s] using h.equation φ hφ hp

theorem uniform_solenoidal_closed (N : ℕ) (ht : 0 < t) (hσ : 0 < σN)
    (e : OrthonormalBasis (Fin d) ℝ E) (hk : NegSobolev κ) (hd : DivergenceFreeKernel κ)
    (hF : BoundedDivergence F 0 e) :
    ClosedEntropySolution (N := N) (fun _ _ => 1) 0 e F 0 κ σN t := by
  let p := fun (_ : ℝ) (_ : Fin N → Cell d) => (1 : ℝ)
  have h := uniform_solenoidal N ht.le σN e hk hd hF
  have hc := (h.interior.weak ht.le).compact ht hσ e hk hd.div_mem hF.measurable
  have hv : ParticleVersion p p t :=
    ⟨h.measurable, h.measurable, ae_eq_refl _, ae_of_all _ fun _ => ae_eq_refl _⟩
  refine hc.closed ht hσ e hk hd.div_mem hF hv h.nonneg h.mass ?_
  intro _ s hs
  exact ⟨_, traceFilter_neBot ht hs, le_rfl, fun _ _ _ => tendsto_const_nhds⟩

end JabinWang.Checks
