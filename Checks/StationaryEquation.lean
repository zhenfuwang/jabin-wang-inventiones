import Checks.DetailedBalance
import Checks.Uniform.Time

/-!
# The stationary particle equation from detailed balance

The spatial drift paired with a test is minus the diffusion term.
A product of the stationary density with the moving test then gives
the weak time identity including its initial pairing.
-/

namespace JabinWang.Checks.DetailedBalance
open MeasureTheory Set Finset
open scoped RealInnerProductSpace

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p φ : (Fin N → Cell d) → ℝ} {e : Fin d → E} {K : Fin d → Cell d → ℝ} {B t : ℝ}

private theorem action (h : DetailedBalance p K B) (hφ : JointPeriodicTest φ)
    (s : ℝ) (i : Fin N) (j : Fin d) :
    particleAction (particleSlice (fun _ => p) s) (functionKernel K) j i
        (fun z => jointPartial i j φ z.2) =
      -(∫ x, p x * jointPartial i j (jointPartial i j φ) x ∂Measure.pi fun _ => torusVolume d) := by
  let μ := particleSlice (fun _ => p) s
  haveI : IsFiniteMeasure μ := particleSlice_finite (fun x => (h.positive x).le) h.mass
  have ha : RelativeAC μ := fun a b hab => relative_ae_particleSlice (fun _ => p) s a b hab
  have hi : Integrable (fun z => jointPartial i j φ z.2) μ :=
    (joint_memLp_top (partial_joint hφ i j)).integrable le_top
  have hk (ψ) (_ : PeriodicTest ψ) :
      functionKernel K j ψ = ∫ x, K j x * ψ x ∂torusVolume d := rfl
  rw [particleAction_of_function hk (h.split.vector_meas j) (h.split.vector_per j)
    (h.split.vector_bound j) ha i hi, pairRow_eq i hi (h.split.vector_meas j)
    (h.split.vector_bound j) (h.split.vector_zero j)]
  unfold μ
  rw [integral_particleSlice h.test.1.continuous.measurable (fun x => (h.positive x).le),
    joint_parts h.test (partial_joint hφ i j) i j, neg_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [h.balance, mul_assoc, mul_comm (jointPartial i j φ x)]
  rfl

theorem drift (h : DetailedBalance p K B) (he : Orthonormal ℝ e)
    (hφ : JointPeriodicTest φ) (s : ℝ) :
    kernelConfiguration (fun _ => p) e 0 (functionKernel K) φ s =
      -(∫ x, p x * jointLaplacian φ x ∂Measure.pi fun _ => torusVolume d) := by
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) :=
    joint_integrable (joint_product h.test (partial_joint (partial_joint hφ i j) i j))
  have hl : jointLaplacian φ =
      fun x => ∑ i, ∑ j, jointPartial i j (jointPartial i j φ) x := rfl
  simp only [kernelConfiguration, kernelParticleDrift, Pi.zero_apply, inner_zero_left,
    integral_zero, zero_add, configuration_coordinate he, h.action hφ s, hl, Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (hi i)), ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (hi i), sum_neg_distrib]

theorem equation (h : DetailedBalance p K B) (he : Orthonormal ℝ e) (ht : 0 ≤ t) :
    InteriorParticleEquation (fun _ => p) e 0 (functionKernel K) 1 t := by
  intro φ hφ η hη
  have hs (s) : JointPeriodicTest (fun x => φ (s, x)) :=
    joint_of_periodic (hφ.smooth.comp (contDiff_const.prodMk contDiff_id)) (hφ.periodic s)
  have ht' := uniform_time ht (φ := fun z => p z.2 * φ z)
    ((h.test.1.comp contDiff_snd).mul hφ.smooth) hη.smooth hη.terminal
  simp only [deriv_const_mul_field] at ht'
  simp only [fun s => h.drift he (hs s) s, one_mul, add_assoc, neg_add_cancel, add_zero]
  exact ht'

theorem solution (h : DetailedBalance p K B) (he : Orthonormal ℝ e) (ht : 0 ≤ t) :
    InteriorEntropySolution (fun _ => p) (configurationTest e p).grad e 0 0
      (functionKernel K) 1 t := by
  have ha := h.testing he t
  exact ⟨ha.measurable, ha.nonneg, ha.mass, h.entropy, ae_of_all _ (fun _ => h.entropy),
    ha.gradient, ha.fisher, ha.current, h.equation he ht,
    (ae_restrict_mem measurableSet_Icc).mono fun _ hs => h.dissipation he hs.1⟩

end JabinWang.Checks.DetailedBalance
