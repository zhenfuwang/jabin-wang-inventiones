import JabinWang.JFA.ShearWeights

/-!
# Lifetime and growth factors for local regularity

Until the exponential scale falls to half its initial value, the
force has a fixed Lipschitz bound. The time interval is independent
of the mesh and the diffusivity.
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

variable {B M δ θ L T t h k : ℝ}

structure Window (M δ θ B T : ℝ) : Prop where
  positive : 0 < δ
  mass : 1 ≤ θ
  nonneg : 0 ≤ M
  rate : 0 ≤ B
  bound : θ / (δ / 2) * M ≤ B
  time : 0 < T
  small : Real.exp ((B+1)*T) ≤ 2

theorem window_exists (hM : 0 ≤ M) (hδ : 0 < δ) (hθ : 1 ≤ θ) :
    ∃ B T, Window M δ θ B T := by
  have hθ' := zero_lt_one.trans_le hθ
  let B := θ / (δ/2) * M
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,Real.log 2 / (B+1),hδ,hθ,hM,hB,le_rfl,div_pos (Real.log_pos (by norm_num))
    (by positivity),?_⟩
  rw [mul_div_cancel₀ _ (by positivity : B+1 ≠ 0), Real.exp_log (by norm_num)]

namespace Window
variable (u : Window M δ θ B T)
include u

theorem grow (ht : t ≤ T) : Real.exp ((B+1)*t) ≤ 2 :=
  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by linarith [u.rate]))).trans u.small

theorem scale (ht : t ≤ T) : δ / 2 ≤ δ / Real.exp ((B+1)*t) :=
  div_le_div_of_nonneg_left u.positive.le (Real.exp_pos _) (u.grow ht)

theorem force (ht : t ≤ T) : θ / (δ / Real.exp ((B+1)*t)) * M ≤ B :=
  (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (zero_le_one.trans u.mass)
    (half_pos u.positive) (u.scale ht)) u.nonneg).trans u.bound

theorem grow_post (ht : t ≤ T) (hh : h ≤ 1) :
    Real.exp ((B+1)*t) * Real.exp (B*h) ≤ 2 * Real.exp B :=
  mul_le_mul (u.grow ht)
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right u.rate hh)) (Real.exp_pos _).le (by norm_num)

end Window

theorem grow_step (B t h : ℝ) :
    Real.exp ((B+1)*(t+h)) = Real.exp ((B+1)*t) * Real.exp (B*h) * Real.exp h := by
  rw [← Real.exp_add,← Real.exp_add]
  ring_nf

def powerRate (k M B : ℝ) (d : ℕ) := kickRate k M 0 d + B + 2*k + 1

theorem powerRate_nonneg (hk : 0 ≤ k) (hM : 0 ≤ M) (hB : 0 ≤ B) (d : ℕ) :
    0 ≤ powerRate k M B d := by
  have hu := kickRate_nonneg hk hM (le_refl (0 : ℝ)) d
  unfold powerRate
  positivity

theorem grow_power (k M B t h : ℝ) (d : ℕ) :
    Real.exp (powerRate k M B d * (t+h)) =
      Real.exp (powerRate k M B d * t) * Real.exp (kickRate k M 0 d * h) *
        Real.exp (B*h) * Real.exp (2*k*h) * Real.exp h := by
  simp only [← Real.exp_add]
  unfold powerRate
  ring_nf


end
end JabinWang.JFA.Split
