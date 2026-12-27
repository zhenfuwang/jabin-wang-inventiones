import Checks.MovingDrift

/-!
# From the configuration PDE to the weak particle equation

Use the weak divergence of the external field against the product
of the density and the test. The time product rule recovers the
initial pairing, including for non-stationary particle densities.
-/

namespace JabinWang.Checks
open MeasureTheory Set Finset

variable {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem joint_continuous_integrable {g : (Fin N → Cell d) → ℝ} (hg : Continuous g) :
    Integrable g (jointVolume N d) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin N → Cell d)) (b := 1))
    |>.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C (uniform_support.mono hC)

theorem joint_laplacian_parts {p φ : (Fin N → Cell d) → ℝ}
    (hp : JointPeriodicTest p) (hφ : JointPeriodicTest φ) :
    (∫ x, jointLaplacian p x * φ x ∂jointVolume N d) =
      -(∑ i, ∑ j, ∫ x, jointPartial i j p x * jointPartial i j φ x ∂jointVolume N d) := by
  have hi (i : Fin N) (j : Fin d) (_ : j ∈ Finset.univ) :=
    joint_integrable (joint_product (partial_joint (partial_joint hp i j) i j) hφ)
  have he : jointLaplacian p = fun x => ∑ i, ∑ j, jointPartial i j (jointPartial i j p) x := rfl
  simp only [he, sum_mul]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (hi i)), ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (hi i), ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => neg_eq_iff_eq_neg.mp (joint_parts (partial_joint hp i j) hφ i j).symm

theorem joint_laplacian_symm {p φ : (Fin N → Cell d) → ℝ}
    (hp : JointPeriodicTest p) (hφ : JointPeriodicTest φ) :
    (∫ x, jointLaplacian p x * φ x ∂jointVolume N d) =
      ∫ x, p x * jointLaplacian φ x ∂jointVolume N d := by
  simp_rw [mul_comm (p _), joint_laplacian_parts hp hφ, joint_laplacian_parts hφ hp,
    mul_comm (jointPartial _ _ p _)]

def StrongParticleSlice (p : ℝ → (Fin N → Cell d) → ℝ) (F : Cell d → E)
    (f : Cell d → ℝ) (e : Fin d → E) (σ s : ℝ) : Prop :=
  ∀ᵐ x ∂jointVolume N d, deriv (fun q => p q x) s =
    σ * jointLaplacian (p s) x - (jointAdvection F e (p s) x + jointDiv f x * p s x)

/-- The strong configuration equation may fail on null sets in both variables. -/
def StrongParticleEquation (p : ℝ → (Fin N → Cell d) → ℝ) (F : Cell d → E)
    (f : Cell d → ℝ) (e : Fin d → E) (σ t : ℝ) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc 0 t), StrongParticleSlice p F f e σ s

namespace MovingDensity
variable {p : ℝ → (Fin N → Cell d) → ℝ} {t s σ : ℝ}
  {e : Fin d → E} {F : Cell d → E} {f : Cell d → ℝ}

theorem tested (h : MovingDensity p t) (hF : BoundedDivergence F f e)
    (heq : StrongParticleSlice p F f e σ s) (hs : s ∈ Icc 0 t)
    {φ : (Fin N → Cell d) → ℝ} (hφ : JointPeriodicTest φ) :
    (∫ x, deriv (fun q => p q x) s * φ x ∂jointVolume N d) =
      (∫ x, p s x * jointAdvection F e φ x ∂jointVolume N d) +
        σ * (∫ x, jointLaplacian (p s) x * φ x ∂jointVolume N d) := by
  have hp := (h.slice _ hs).test
  have hl := joint_continuous_integrable ((continuous_jointLaplacian hp.1).mul hφ.1.continuous)
  have hd : Integrable (fun x =>
      (jointAdvection F e (p s) x + jointDiv f x * p s x) * φ x) (jointVolume N d) :=
    ((joint_advection_integrable hF hp).add
      ((joint_div_integrable hF N).mul_of_top_left (joint_top hp))).mul_of_top_left (joint_top hφ)
  have hx : (fun x => deriv (fun q => p q x) s * φ x) =ᵐ[jointVolume N d]
      (fun x => σ * (jointLaplacian (p s) x * φ x) -
        (jointAdvection F e (p s) x + jointDiv f x * p s x) * φ x) := by
    filter_upwards [heq] with x hx
    simp only [hx, sub_mul, mul_assoc σ]
  rw [integral_congr_ae hx]
  rw [integral_sub (hl.const_mul σ) hd, integral_const_mul, joint_field_weighted hF hp hφ]
  ring

theorem equation (h : MovingDensity p t) (ht : 0 ≤ t) (hF : BoundedDivergence F f e)
    (heq : StrongParticleEquation p F f e σ t) :
    InteriorParticleEquation (law p t) e F 0 σ t := by
  intro φ hφ η hη
  have hi := uniform_time ht (φ := fun z => p z.1 z.2 * φ z)
    (h.smooth.mul hφ.smooth) hη.smooth hη.terminal
  refine Eq.trans ?_ (hi.trans (congrArg Neg.neg ?_))
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [law_eq p hs, law_eq p (left_mem_Icc.mpr ht)]
  · refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht, restrict_Ioc_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Icc, heq] with s hs hqs
    have h₁ : Integrable (fun x => deriv (fun u => p u x) s * φ (s, x)) (jointVolume N d) :=
      joint_continuous_integrable ((h.time_continuous.mul hφ.smooth.continuous).comp
        (continuous_const.prodMk continuous_id))
    have h₂ : Integrable (fun x => p s x * deriv (fun u => φ (u, x)) s) (jointVolume N d) :=
      joint_continuous_integrable ((h.smooth.continuous.mul hφ.time).comp
        (continuous_const.prodMk continuous_id))
    have hr (x : Fin N → Cell d) :
        deriv (fun q => p q x * φ (q, x)) s =
          deriv (fun q => p q x) s * φ (s, x) + p s x * deriv (fun q => φ (q, x)) s :=
      ((h.time_deriv x s).mul
        (((hφ.smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by simp) s).hasDerivAt)).deriv
    simp only [hr, h.configuration ht hF (hφ.slice s), law_eq p hs]
    rw [integral_add h₁ h₂, h.tested hF hqs hs (hφ.slice s),
      joint_laplacian_symm (h.slice _ hs).test (hφ.slice s)]
    ring

end MovingDensity
end JabinWang.Checks
