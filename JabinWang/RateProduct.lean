import JabinWang.CompactParticle

/-!
# Multiplying a joint test by a time cutoff

The drift is homogeneous on almost every time slice because each
regularized integral is homogeneous and its limit exists. The only
extra term in the particle equation is the derivative of the cutoff.
-/

namespace JabinWang
open MeasureTheory Set Filter Finset
open scoped ContDiff RealInnerProductSpace ENNReal Topology

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : ℝ → (Fin N → Cell d) → ℝ} {w : Fin N → ℝ × (Fin N → Cell d) → E}
  {e : Fin d → E} {F : Cell d → E} {κ : KernelDistribution d}
  {W : Fin d → Fin d → Cell d → ℝ} {U : Fin d → Cell d → ℝ} {s t σN K : ℝ}
  {φ : ℝ × (Fin N → Cell d) → ℝ} {η : ℝ → ℝ}
  {ψ : (Fin N → Cell d) → ℝ}

theorem kernelConfiguration_mul (hψ : JointPeriodicTest ψ)
    (hl : PairLimits (particleSlice ρ s) κ e (configurationTest e ψ)) (a : ℝ) :
    kernelConfiguration ρ e F κ (fun x => ψ x * a) s = kernelConfiguration ρ e F κ ψ s * a := by
  unfold kernelConfiguration kernelParticleDrift
  rw [mul_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [configuration_grad_mul_const hψ, real_inner_smul_right, real_inner_smul_left,
    integral_const_mul, mul_add, mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  refine Tendsto.limUnder_eq ((hl i j).const_mul a |>.congr' ?_)
  filter_upwards with n
  simp only [pairRow, mul_assoc, integral_const_mul, ← mul_sum, mul_div_assoc]

namespace ParticleTestingData

theorem continuous_slices (h : ParticleTestingData ρ w e F t)
    {g : ℝ × (Fin N → Cell d) → ℝ} (hg : Continuous g) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable (fun x => ρ s x * g (s, x))
      (Measure.pi fun _ => torusVolume d) := by
  let m := Measure.pi (fun _ : Fin N => torusVolume d)
  haveI : IsFiniteMeasure (particleLaw m ρ t) := particleLaw_finite h.measurable h.nonneg h.mass
  have hi : Integrable g (particleLaw m ρ t) := continuous_particle_integrable hg
  have hw : Measurable (fun z : ℝ × (Fin N → Cell d) => ENNReal.ofReal (ρ z.1 z.2)) :=
    h.measurable.ennreal_ofReal
  have hu : Integrable (fun z => ρ z.1 z.2 * g z) ((volume.restrict (Ioc 0 t)).prod m) := by
    simpa only [ENNReal.toReal_ofReal (h.nonneg _ _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hw
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact hu.prod_right_ae

theorem rate_mul (h : ParticleTestingData ρ w e F t)
    (he : Orthonormal ℝ e) (hk : KernelSplit κ W U K)
    (hφ : MovingConfiguration φ) (hη : ContDiff ℝ ∞ η) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t),
      particleRate ρ e F κ σN (fun z => φ z * η z.1) s =
        (∫ x, ρ s x * φ (s, x) ∂Measure.pi fun _ => torusVolume d) * deriv η s +
          particleRate ρ e F κ σN φ s * η s := by
  filter_upwards [h.continuous_slices hφ.smooth.continuous, h.continuous_slices hφ.time,
    relativeTests_particleSlice h.measurable h.nonneg h.mass he h.fisher h.gradient,
    ae_restrict_mem measurableSet_Icc] with s hs ht hq hst
  haveI := particleSlice_finite (h.nonneg s) (h.mass s hst)
  have ha : RelativeAC (particleSlice ρ s) := fun i l hil => relative_ae_particleSlice ρ s i l hil
  have hl := (hq _ (.inl ⟨_, hφ.slice s, rfl⟩)).limits hk ha
  have hd (x : Fin N → Cell d) :
      deriv (fun q => φ (q, x) * η q) s =
        deriv (fun q => φ (q, x)) s * η s + φ (s, x) * deriv η s :=
    deriv_mul ((hφ.smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s)
      (hη.differentiable (by simp) s)
  simp only [particleRate, hd, kernelConfiguration_mul (hφ.slice s) hl,
    jointLaplacian_mul_const (hφ.slice s), mul_add, ← mul_assoc]
  erw [integral_add (ht.mul_const (η s)) (hs.mul_const (deriv η s))]
  simp only [integral_mul_const]
  ring

end ParticleTestingData
end JabinWang
