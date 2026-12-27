import JabinWang.FisherBarycenter

/-!
# From the Fisher integrand to an unweighted derivative estimate

Cauchy–Schwarz on the two square roots works up to the vacuum.
The convention on the zero set is essential for the L¹ conclusion.
-/

namespace JabinWang
open MeasureTheory Real
open scoped ENNReal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem memLp_sqrt_two {p : X → ℝ} (hi : Integrable p μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) :
    MemLp (fun x => √(p x)) 2 μ :=
  (memLp_two_iff_integrable_sq hi.aemeasurable.sqrt.aestronglyMeasurable).mpr
    (hi.congr (hp.mono fun _ hx => (Real.sq_sqrt hx).symm))

theorem integral_sqrt_mul_sqrt_le {f g : X → ℝ}
    (hi : Integrable f μ) (hj : Integrable g μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hg : ∀ᵐ x ∂μ, 0 ≤ g x) :
    (∫ x, √(f x) * √(g x) ∂μ) ≤ √(∫ x, f x ∂μ) * √(∫ x, g x ∂μ) := by
  have ha : MemLp (fun x => √(f x)) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact memLp_sqrt_two hi hf
  have hb : MemLp (fun x => √(g x)) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact memLp_sqrt_two hj hg
  have hu := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun _ => Real.sqrt_nonneg _) ha hb
  have ea : (∫ x, √(f x) ^ 2 ∂μ) = ∫ x, f x ∂μ :=
    integral_congr_ae (hf.mono fun _ hx => Real.sq_sqrt hx)
  have eb : (∫ x, √(g x) ^ 2 ∂μ) = ∫ x, g x ∂μ :=
    integral_congr_ae (hg.mono fun _ hx => Real.sq_sqrt hx)
  simp only [Real.rpow_two, ea, eb, ← Real.sqrt_eq_rpow] at hu
  exact hu

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem fisherCost_residual {r : ℝ} {u : E} (hr : 0 ≤ r) (hv : r = 0 → u = 0) (b : E) :
    ‖u - r • b‖ = √r * √(fisherCost r u b) := by
  rcases hr.eq_or_lt with hz | hp
  · simp [hv hz.symm, hz.symm]
  have he : u - r • b = r • (r⁻¹ • u - b) := by
    rw [smul_sub, smul_inv_smul₀ hp.ne']
  rw [he, norm_smul, Real.norm_of_nonneg hr, fisherCost, Real.sqrt_mul hr,
    Real.sqrt_sq (norm_nonneg _), ← mul_assoc, Real.mul_self_sqrt hr]

theorem DensityGradientData.residual_le {f : X → ℝ} {u b : X → E}
    (h : DensityGradientData μ f u) (hi : Integrable (fun x => fisherCost (f x) (u x) (b x)) μ) :
    Integrable (fun x => ‖u x - f x • b x‖) μ ∧
    (∫ x, ‖u x - f x • b x‖ ∂μ) ≤
      √(∫ x, f x ∂μ) * √(∫ x, fisherCost (f x) (u x) (b x) ∂μ) := by
  let g := fun x => fisherCost (f x) (u x) (b x)
  have hg : ∀ᵐ x ∂μ, 0 ≤ g x := h.nonneg.mono fun _ hx => fisherCost_nonneg hx _ _
  have he : (fun x => ‖u x - f x • b x‖) =ᵐ[μ] fun x => √(f x) * √(g x) := by
    filter_upwards [h.nonneg, h.vacuum] with x hx hv using fisherCost_residual hx hv (b x)
  exact ⟨((memLp_sqrt_two h.density h.nonneg).integrable_mul
      (memLp_sqrt_two hi hg)).congr he.symm,
    (integral_congr_ae he).trans_le (integral_sqrt_mul_sqrt_le h.density hi h.nonneg hg)⟩

end JabinWang
