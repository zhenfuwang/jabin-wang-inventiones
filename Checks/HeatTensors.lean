import Checks.TensorSolution
import Checks.HeatObservation
import Checks.HeatTheorem

/-!
# Evolving particles in a singular shear

Both particle and reference densities now move. They start at the
same product and evolve with possibly distinct positive diffusivities.
The unbounded shear is tangent to the level sets of both densities.
-/

namespace JabinWang.Checks
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ} {σ τ M s t : ℝ}

theorem heat_shear_equation (σ t : ℝ) :
    PointwiseReferenceEquation 0 (shearField singularProfile) 0 (heatProfile σ) shearBasis σ t := by
  refine ae_of_all _ fun s => ae_of_all _ fun x => ?_
  rw [heat_equation]
  simp [Fin.sum_univ_two, heat_horizontal, shearField, real_inner_smul_left,
    orthonormal_iff_ite.mp shearBasis_orthonormal, kernelDiv]

noncomputable def heatParticles (N : ℕ) (τ t : ℝ) :=
  MovingDensity.law (tensor N (heatProfile τ)) t

theorem heatParticles_at (N : ℕ) (τ : ℝ) (hs : s ∈ Icc 0 t) :
    heatParticles N τ t s = productDensity N (heatProfile τ s) := by
  rw [heatParticles, MovingDensity.law_eq _ hs]
  rfl

theorem heatParticles_move (hN : 0 < N) (hτ : 0 < τ) (hs : s ∈ Ioc 0 t) :
    heatParticles N τ t s 0 < heatParticles N τ t 0 0 := by
  rw [heatParticles_at _ _ (Ioc_subset_Icc_self hs),
    heatParticles_at _ _ (left_mem_Icc.mpr (hs.1.le.trans hs.2))]
  have hd : heatProfile τ s 0 < heatProfile τ 0 0 := by
    simp only [heatProfile, cosinePotential, Pi.zero_apply, zero_mul, Real.cos_zero,
      mul_one, add_lt_add_iff_left, heatAmplitude, mul_zero]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by
      rw [neg_mul, neg_mul]
      have := hs.1
      exact neg_lt_zero.mpr (by positivity))) (by norm_num)
  simpa [productDensity] using pow_lt_pow_left₀ hd (zero_le_one.trans (heat_peak τ s).le) hN.ne'

theorem heatParticles_solution (N : ℕ) (ht : 0 < t) (hτ : 0 < τ) :
    EntropySolution (heatParticles N τ t) shearBasis (shearField singularProfile) 0 0 τ t :=
  tensor_solution ht (by norm_num : (0 : ℝ) < 1 / 2) hτ (EuclideanSpace.basisFun (Fin 2) ℝ)
    (singularShear_current N).1 (heat_reference hτ t) (heat_shear_equation τ t) N

theorem heatParticles_initial (N : ℕ) (ht : 0 ≤ t) (τ σ : ℝ) :
    particleKL (torusVolume 2) (heatParticles N τ t 0) (heatProfile σ 0) = 0 := by
  rw [heatParticles_at _ _ (left_mem_Icc.mpr ht)]
  have he : heatProfile τ 0 = heatProfile σ 0 := by
    funext x
    simp [heatProfile, heatAmplitude]
  rw [he]
  have hm : (∫ x, heatProfile σ 0 x ∂torusVolume 2) = 1 := by
    have h := (heat_reference zero_lt_one 0).mass 0 (by simp)
    simpa [heatProfile, heatAmplitude] using h
  have hp (x) : 0 ≤ heatProfile σ 0 x := by
    have h := (heat_bounds zero_lt_one le_rfl x).1
    simp [heatProfile, heatAmplitude] at h ⊢
    linarith
  exact (particleKL_eq_zero_iff (ae_of_all _ (productDensity_nonneg N hp))
    (integral_productDensity N hm) (ae_of_all _ hp) hm).mpr (ae_eq_refl _)

/-- A matching two-sided order in the diffusivity error for any fixed
positive observation time and bounded positive diffusivities. -/
theorem heatParticles_sandwich (hN : 0 < N) (ht : 0 < t) (hs : s ∈ Icc 0 t)
    (hσ : 0 < σ) (hτ : 0 < τ) (hσM : σ ≤ M) (hτM : τ ≤ M) :
    let H := particleKL (torusVolume 2) (heatParticles N τ t s) (heatProfile σ s)
    let L := (2 : ℝ) * (FirstOrder.size (heatProfile σ) t / (1 / 2))
    ENNReal.ofReal (heatLower M s * (σ - τ)^2) ≤ H ∧
      H ≤ ENNReal.ofReal (viscosityRate σ τ L * s) := by
  intro H L
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hu := tensor_bound ht hc hc hτ (EuclideanSpace.basisFun (Fin 2) ℝ)
    (singularShear_current N).1 (heat_reference hσ t) (heat_shear_equation σ t)
    (heat_reference hτ t) (heat_shear_equation τ t) hN s hs
  have h₀ := heatParticles_initial N ht.le τ σ
  rw [heatParticles_at _ _ (left_mem_Icc.mpr ht.le)] at h₀
  unfold H
  rw [heatParticles_at _ _ hs]
  refine ⟨heat_kl_lower hN hs.1 hσ hτ hσM hτM, ?_⟩
  simpa only [tensor, h₀, zero_add, Nat.cast_ofNat, L] using hu

end JabinWang.Checks
