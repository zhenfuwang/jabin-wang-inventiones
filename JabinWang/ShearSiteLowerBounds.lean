import JabinWang.ShearSiteBound

/-!
# Additive backgrounds preserving a site bound
-/

namespace JabinWang

open MeasureTheory Filter Real Waves Concentration EnergyTest
open Set hiding center
open scoped ENNReal Topology RealInnerProductSpace ContDiff

noncomputable section

namespace Shear

open Green

variable {m N : ℕ} {T σ θ s t A B C D : ℝ} {g u : Cell m → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : Fin (m+1) → E} {F H : Cell (m+1) → E} {f : Cell (m+1) → ℝ}
  {κ τ : KernelDistribution (m+1)} {K : Fin m → Cell (m+1) → ℝ}
  {p : State N m → ℝ} {ρ : ℝ → State N m → ℝ} {w : Fin N → Slab N m → E}
  {η : ℝ → ℝ} {μ : Measure (Slab N m)}

variable {a b r δ : ℝ}

theorem SiteBound.of_relative (he : Orthonormal ℝ e) (hb : b < 1)
    (hu : ∀ᵐ x ∂torusVolume (m+1), ‖H x‖ ≤ C + b * ‖g (transverse x)‖) :
    SiteBound (field e g + H) g := by
  refine ⟨C / (1-b),1 / (1-b),hu.mono fun x hx => ?_⟩
  rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ (sub_pos.mpr hb),Pi.add_apply]
  have h := norm_sub_le (field e g x + H x) (H x)
  rw [add_sub_cancel_right,norm_field he] at h
  linarith

theorem SiteBound.of_sign (he : Orthonormal ℝ e)
    (hu : ∀ᵐ x ∂torusVolume (m+1), 0 ≤ g (transverse x) * ⟪H x,e 0⟫) :
    SiteBound (field e g + H) g := by
  refine ⟨0,1,hu.mono fun x hx => ?_⟩
  have hv := abs_real_inner_le_norm ((field e g + H) x) (e 0)
  rw [he.norm_eq_one,mul_one] at hv
  rw [zero_add,one_mul,Real.norm_eq_abs]
  refine le_trans ?_ hv
  rw [Pi.add_apply,inner_add_left,field,real_inner_smul_left,real_inner_self_eq_norm_sq,
    he.norm_eq_one,one_pow,mul_one]
  exact (sq_le_sq.mp (by nlinarith [sq_nonneg ⟪H x,e 0⟫]))

end Shear

end

end JabinWang
