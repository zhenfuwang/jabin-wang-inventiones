import JabinWang.JFA.KineticScheme
import JabinWang.JFA.MomentPower

/-!
# Uniform bounds for the random velocity displacements
-/

namespace JabinWang.JFA.Split
open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section

open scoped RealInnerProductSpace

variable {J ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {M k h τ : ℝ}

def reflect (J : Type*) : (J → Bool) ≃ (J → Bool) :=
  ⟨fun ω j => !(ω j),fun ω j => !(ω j),fun _ => by simp,fun _ => by simp⟩

theorem reflect_noise (e : OrthonormalBasis (Fin d) ℝ V)
    (ω : ι × Fin d → Bool) (i : ι) : noise e (reflect _ ω) i = -noise e ω i := by
  have hc (j) : coin (reflect _ ω) j = -coin ω j := by
    cases hz : ω j <;> simp [coin,reflect,hz]
  simp only [noise,hc,neg_smul,Finset.sum_neg_distrib]

theorem reflected_exp [Fintype J] [DecidableEq J] {f : (J → Bool) → ℝ} {A : ℝ}
    (he : ∀ ω, f (reflect _ ω) = -f ω) (hb : ∀ ω, |f ω| ≤ A) :
    (𝔼 ω, Real.exp (f ω)) ≤ Real.exp (A^2/2) := by
  have hs := (reflect J).sum_comp (fun ω => Real.exp (f ω))
  simp only [he] at hs
  have hneg : (𝔼 ω, Real.exp (-f ω)) = 𝔼 ω, Real.exp (f ω) := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, hs]
  calc
    _ = 𝔼 ω, Real.cosh (f ω) := by
      simp_rw [Real.cosh_eq, ← Finset.expect_div,Finset.expect_add_distrib,hneg]
      ring
    _ ≤ 𝔼 _ : J → Bool, Real.cosh A := Finset.expect_le_expect
      fun ω _ => Real.cosh_le_cosh.mpr ((hb ω).trans (le_abs_self _))
    _ ≤ _ := by rw [Fintype.expect_const]; exact Real.cosh_le_exp_half_sq _

theorem amplitude_pos (hτ : 0 < τ) (hh : 0 < h) : 0 < amplitude τ h :=
  Real.sqrt_pos.mpr (by positivity)

theorem amplitude_scale (hτ : 0 ≤ τ) (h : ℝ) :
    amplitude τ h = Real.sqrt (2*τ) * Real.sqrt h := Real.sqrt_mul (by positivity) _

def speed (M τ : ℝ) (d : ℕ) := M + Real.sqrt (2*τ) * d

theorem speed_nonneg (hM : 0 ≤ M) (τ : ℝ) (d : ℕ) : 0 ≤ speed M τ d := by
  unfold speed
  positivity

theorem small_step (hh : 0 < h) (hle : h ≤ 1) : h ≤ Real.sqrt h :=
  (Real.le_sqrt hh.le hh.le).mpr (by nlinarith)

theorem increment_scale (e : OrthonormalBasis (Fin d) ℝ V) (hτ : 0 ≤ τ)
    (hh : 0 < h) (hle : h ≤ 1) {b : ι → V} (ω : ι × Fin d → Bool) (i : ι)
    (hb : ‖b i‖ ≤ M) :
    ‖increment e h (amplitude τ h) b ω i‖ ≤ speed M τ d * Real.sqrt h := by
  refine (increment_bound e h (amplitude τ h) b ω i).trans ?_
  rw [abs_of_pos hh,amplitude_scale hτ,abs_of_nonneg (by positivity),speed,add_mul]
  apply add_le_add
  · rw [mul_comm]
    exact mul_le_mul hb (small_step hh hle) hh.le ((norm_nonneg _).trans hb)
  · exact le_of_eq (by ring)

theorem radius_power_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k)
    (hs : b - a ≤ a*c) : b^k ≤ a^k * Real.exp (k*c) := by
  rw [Real.rpow_def_of_pos ha,Real.rpow_def_of_pos hb,← Real.exp_add,Real.exp_le_exp]
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have he : b / a ≤ 1 + c := (div_le_iff₀ ha).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right (show Real.log b - Real.log a ≤ c by linarith) hk]

end
end JabinWang.JFA.Split
