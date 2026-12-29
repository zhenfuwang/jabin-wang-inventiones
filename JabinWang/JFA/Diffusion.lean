import JabinWang.JFA.Fluctuation

/-!
# The three diffusion estimates in Section 2

The weak solution has diffusivity τ and velocity score u. The reference
has diffusivity σ and score s. The cross term includes the integration by
parts of the reference Laplacian. All estimates hold in any real Hilbert
space and can be summed over the particles.
-/

namespace JabinWang.JFA

open MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {τ σ : ℝ}

/-- Diffusion contribution to the time derivative of the cross entropy
with the sign convention that the integrand is the log reference density. -/
def crossDiff (τ σ : ℝ) (u s : V) : ℝ :=
  σ * ‖s‖ ^ 2 - (τ + σ) * ⟪u,s⟫

/-- The loss allowed when adding the cross term to entropy dissipation. -/
def DiffusionBound (τ σ : ℝ) (loss : V → V → ℝ) : Prop :=
  ∀ u s, 0 ≤ loss u s ∧ -(τ * ‖u‖ ^ 2 + crossDiff τ σ u s) ≤ loss u s

theorem diffusion_equal_identity (τ : ℝ) (u s : V) :
    τ * ‖u‖ ^ 2 + crossDiff τ τ u s = τ * ‖u - s‖ ^ 2 := by
  rw [norm_sub_sq_real, crossDiff]
  ring

/-- Case I includes the deterministic equations. -/
theorem diffusion_equal (hτ : 0 ≤ τ) :
    DiffusionBound τ τ (fun _ _ : V => 0) := by
  intro u s
  rw [diffusion_equal_identity]
  exact ⟨le_rfl, neg_nonpos.mpr (mul_nonneg hτ (sq_nonneg _))⟩

/-- The square in Case II. This identity does not require τ to be positive. -/
theorem diffusion_positive_identity (hσ : 0 < σ) (τ : ℝ) (u s : V) :
    τ * ‖u‖ ^ 2 + crossDiff τ σ u s =
      σ * ‖((τ + σ) / (2 * σ)) • u - s‖ ^ 2 - (τ - σ) ^ 2 / (4 * σ) * ‖u‖ ^ 2 := by
  rw [crossDiff, norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp
  ring

/-- The coefficient multiplying the time integral of the weak solution's
entropy dissipation. It tends to zero when τ tends to a positive σ. -/
noncomputable def mismatch (τ σ : ℝ) : ℝ := (τ - σ) ^ 2 / (4 * σ * τ)

theorem mismatch_nonneg (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) : 0 ≤ mismatch τ σ := by
  unfold mismatch
  positivity

theorem diffusion_positive (hτ : 0 < τ) (hσ : 0 < σ) :
    DiffusionBound τ σ (fun (u _ : V) => mismatch τ σ * (τ * ‖u‖ ^ 2)) := by
  intro u s
  refine ⟨mul_nonneg (mismatch_nonneg hτ.le hσ.le) (by positivity), ?_⟩
  have he : mismatch τ σ * (τ * ‖u‖ ^ 2) = (τ - σ) ^ 2 / (4 * σ) * ‖u‖ ^ 2 := by
    unfold mismatch
    field_simp
  dsimp only
  rw [diffusion_positive_identity hσ, he]
  linarith only [mul_nonneg hσ.le (sq_nonneg ‖((τ + σ) / (2 * σ)) • u - s‖)]

theorem diffusion_vanishing_identity (τ : ℝ) (u s : V) :
    τ * ‖u‖ ^ 2 + crossDiff τ 0 u s =
      τ * ‖u - (1 / 2 : ℝ) • s‖ ^ 2 - τ / 4 * ‖s‖ ^ 2 := by
  rw [crossDiff, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- Case III uses the reference score evaluated under the particle law. -/
theorem diffusion_vanishing (hτ : 0 ≤ τ) :
    DiffusionBound τ 0 (fun (_ s : V) => τ / 4 * ‖s‖ ^ 2) := by
  intro u s
  refine ⟨by positivity, ?_⟩
  rw [diffusion_vanishing_identity]
  linarith only [mul_nonneg hτ (sq_nonneg ‖u - (1 / 2 : ℝ) • s‖)]

variable {ι Y : Type*} [Fintype ι]

/-- Sum of the indicated function of the two velocity scores, at one configuration. -/
def scoreSum (c : V → V → ℝ) (U S : Y → ι → V) (y : Y) : ℝ :=
  ∑ i, c (U y i) (S y i)

/-- Entropy dissipation including the diffusion coefficient. -/
def dissipation (τ : ℝ) (U : Y → ι → V) (y : Y) : ℝ :=
  ∑ i, τ * ‖U y i‖ ^ 2

omit [InnerProductSpace ℝ V] in
theorem dissipation_nonneg (hτ : 0 ≤ τ) (U : Y → ι → V) (y : Y) :
    0 ≤ dissipation τ U y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg hτ (sq_nonneg _)

theorem DiffusionBound.sum {loss : V → V → ℝ} (h : DiffusionBound τ σ loss)
    (U S : Y → ι → V) (y : Y) :
    0 ≤ scoreSum loss U S y ∧
    -(dissipation τ U y + scoreSum (crossDiff τ σ) U S y) ≤ scoreSum loss U S y := by
  unfold scoreSum dissipation
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact ⟨Finset.sum_nonneg fun i _ => (h (U y i) (S y i)).1,
    Finset.sum_le_sum fun i _ => (h (U y i) (S y i)).2⟩

end JabinWang.JFA
