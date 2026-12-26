import Checks.Uniform.Partial
import JabinWang.ClosedProduction

/-!
# Smooth positive stationary particle densities

The density on configuration space may be correlated. Its ordinary
derivatives supply the weak gradient, and compactness gives finite
entropy and Fisher information. No balance equation is used yet.
-/

namespace JabinWang.Checks
open MeasureTheory Set Finset
open scoped ContDiff RealInnerProductSpace ENNReal

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p φ : (Fin N → Cell d) → ℝ} {e : Fin d → E}

structure StationaryDensity (p : (Fin N → Cell d) → ℝ) : Prop where
  test : JointPeriodicTest p
  positive : ∀ x, 0 < p x
  mass : (∫ x, p x ∂Measure.pi fun _ => torusVolume d) = 1

theorem joint_product (hp : JointPeriodicTest p) (hφ : JointPeriodicTest φ) :
    JointPeriodicTest (fun x => p x * φ x) :=
  joint_of_periodic (hp.1.mul hφ.1) (fun a x => by simp only [hp.2.1 a x, hφ.2.1 a x])

theorem joint_parts (hp : JointPeriodicTest p) (hφ : JointPeriodicTest φ) (i : Fin N) (j : Fin d) :
    (∫ x, p x * jointPartial i j φ x ∂Measure.pi fun _ => torusVolume d) =
      -(∫ x, jointPartial i j p x * φ x ∂Measure.pi fun _ => torusVolume d) := by
  have h := integral_jointPartial (joint_product hp hφ) i j
  have he : jointPartial i j (fun x => p x * φ x) =
      fun x => p x * jointPartial i j φ x + jointPartial i j p x * φ x := by
    funext x
    simp only [jointPartial, fderiv_fun_mul (hp.1.differentiable (by simp) x)
      (hφ.1.differentiable (by simp) x), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [he, integral_add (joint_integrable (joint_product hp (partial_joint hφ i j)))
    (joint_integrable (joint_product (partial_joint hp i j) hφ))] at h
  exact eq_neg_of_add_eq_zero_left h

theorem configuration_coordinate (he : Orthonormal ℝ e) (φ : (Fin N → Cell d) → ℝ)
    (i : Fin N) (j : Fin d) (z : ℝ × (Fin N → Cell d)) :
    ⟪(configurationTest e φ).grad i z, e j⟫ = jointPartial i j φ z.2 := by
  simp [configurationTest, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he, jointPartial]

namespace StationaryDensity

theorem gradient (h : StationaryDensity p) (he : Orthonormal ℝ e) (s : ℝ) :
    JointGradient (fun _ => p) (configurationTest e p).grad e s := by
  intro i j φ hφ
  simp only [configuration_coordinate he]
  exact joint_parts h.test hφ i j

theorem entropy (h : StationaryDensity p) :
    Integrable (fun x => p x * Real.log (p x)) (Measure.pi fun _ => torusVolume d) := by
  have hl : JointPeriodicTest (fun x => Real.log (p x)) :=
    joint_of_periodic (h.test.1.log (fun x => (h.positive x).ne'))
      (fun a x => congrArg Real.log (h.test.2.1 a x))
  exact joint_integrable (joint_product h.test hl)

theorem fisher (h : StationaryDensity p) (e : Fin d → E) (s : ℝ) :
    FisherData (fun _ => p) (configurationTest e p).grad s := by
  have hc (i) : Continuous ((configurationTest e p).grad i) := by
    change Continuous (fun z : ℝ × (Fin N → Cell d) => ∑ j, jointPartial i j p z.2 • e j)
    exact continuous_finset_sum _ fun j _ =>
      ((partial_joint h.test i j).1.continuous.comp continuous_snd).smul continuous_const
  refine ⟨fun i => (hc i).aestronglyMeasurable, fun i => ae_of_all _ fun z hz =>
    ((h.positive z.2).ne' hz).elim, fun i => ?_⟩
  have hcont := ((hc i).norm.pow 2).div (h.test.1.continuous.comp continuous_snd)
    (fun z => (h.positive z.2).ne')
  let r := fun (_ : ℝ) (_ : Fin N → Cell d) => (1 : ℝ)
  let m := Measure.pi fun _ : Fin N => torusVolume d
  have he : particleLaw m r s = (volume.restrict (Ioc 0 s)).prod m := by
    simp [particleLaw, r]
  haveI : IsFiniteMeasure (particleLaw m r s) := by rw [he]; infer_instance
  have hi := continuous_particle_integrable (ρ := r) (s := s) hcont
  rw [he] at hi
  exact hi

theorem testing (h : StationaryDensity p) (he : Orthonormal ℝ e) (t : ℝ) :
    ParticleTestingData (fun _ => p) (configurationTest e p).grad e 0 t := by
  refine ⟨h.test.1.continuous.measurable.comp measurable_snd,
    fun _ x => (h.positive x).le, fun _ _ => h.mass, ae_of_all _ (h.gradient he),
    ae_of_all _ (h.fisher e), ?_⟩
  intro φ _ η _
  simp

end StationaryDensity
end JabinWang.Checks
