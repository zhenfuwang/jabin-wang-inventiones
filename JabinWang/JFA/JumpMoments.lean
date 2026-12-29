import JabinWang.JFA.NoiseScale

/-!
# Exact first and second moments of the random displacement

The mixed drift and noise terms cancel. The remaining quadratic drift
term will have order two in the time step.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {J E : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : J → E) (u : E) (h r : ℝ)

def jump (ω : J → Bool) := h • u + r • ∑ j, coin ω j • a j

omit [DecidableEq J] in
theorem linear_jump (L : E →L[ℝ] ℝ) (ω : J → Bool) :
    L (jump a u h r ω) = h * L u + r * ∑ j, coin ω j * L (a j) := by
  simp [jump,map_sum]

theorem jump_mean (L : E →L[ℝ] ℝ) :
    (𝔼 ω, L (jump a u h r ω)) = h * L u := by
  simp only [linear_jump,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_sum_comm,← Finset.expect_mul,mean_coin,zero_mul,Finset.sum_const_zero,
    mul_zero,add_zero,Fintype.expect_const]

theorem jump_signed (L : E →L[ℝ] ℝ) (j : J) :
    (𝔼 ω, coin ω j * L (jump a u h r ω)) = r * L (a j) := by
  simp only [linear_jump,mul_add,mul_left_comm (coin _ j) r,Finset.mul_sum,
    ← mul_assoc (coin _ j) (coin _ _),Finset.expect_add_distrib,
    ← Finset.mul_expect,Finset.expect_sum_comm,← Finset.expect_mul,mean_coin,
    covariance,zero_mul,zero_add]
  simp

theorem jump_variance (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (𝔼 ω, B (jump a u h r ω) (jump a u h r ω)) =
      h^2 * B u u + r^2 * ∑ j, B (a j) (a j) := by
  have he (ω) : B (jump a u h r ω) (jump a u h r ω) =
      h * B.flip u (jump a u h r ω) +
        r * ∑ j, coin ω j * B.flip (a j) (jump a u h r ω) :=
    linear_jump a u h r (B (jump a u h r ω)) ω
  simp only [he,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_sum_comm,jump_signed,jump_mean,← Finset.mul_sum]
  simp only [ContinuousLinearMap.flip_apply]
  ring

theorem avg_error {A : Type*} [Fintype A] [Nonempty A] {f : A → ℝ} {C : ℝ}
    (h : ∀ ω, |f ω| ≤ C) : |𝔼 ω, f ω| ≤ C :=
  (abs_avg f).trans ((Finset.expect_le_expect fun ω _ => h ω).trans_eq (Fintype.expect_const _))

variable {ι V Y : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {X : Coordinates ι Y V} {d : ℕ} {M τ : ℝ} {h : ℝ}
    (e : OrthonormalBasis (Fin d) ℝ V)

theorem vector_jump (hX : CanonicalFrame X) (h r : ℝ) (b : ι → V) (ω : ι × Fin d → Bool) :
    vector X (increment e h r b ω) = jump (axis X e) (vector X b) h r ω := by
  rw [vector_increment e hX,vector_noise e hX,jump]

theorem jump_bound (hX : CanonicalFrame X) (hτ : 0 ≤ τ)
    (hh : 0 < h) (hle : h ≤ 1) {b : ι → V} (hb : ∀ i, ‖b i‖ ≤ M)
    (ω : ι × Fin d → Bool) :
    ‖jump (axis X e) (vector X b) h (amplitude τ h) ω‖ ≤
      (Fintype.card ι * speed M τ d) * Real.sqrt h := by
  rw [← vector_jump e hX,mul_assoc]
  exact vector_bound hX fun i => increment_scale e hτ hh hle ω i (hb i)


end
end JabinWang.JFA.Split
